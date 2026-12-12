# frozen_string_literal: true

# Reads a Ruby program and the files it loads with `require_relative`, and
# returns, for each method that carries a contract, the two programs the
# contract is a statement about (`Books/Contracts/Contract.lean`):
#
#   pre:   the definitions; the precondition block's parameters bound to the
#          arguments; the precondition's body.
#   post:  the definitions; the method called on the arguments; the
#          postcondition block's parameters bound to the arguments and the
#          result; the sig's return type checked; the postcondition's body.
#   setup: the definitions; the receiver stored in `$contract_recv__`; the
#          `modifies` block's parameters bound to the arguments; its Array.
#   call:  `$contract_recv__` called on the arguments, continued from where
#          `setup` ends.
#
# Each argument is built from values a later stage quantifies over (its
# "leaves"): an Integer or a String is one leaf, written as a literal chosen not
# to occur anywhere else (`SENTINELS`, `STRING_SENTINELS`) so that it can be
# replaced by a variable; an instance of a class defined in the program is
# `K.new(…)` on leaves of its own, by the `sig` on `K#initialize`. The programs
# store each argument once, so the method, the postcondition and the `modifies`
# list all see the same object.
#
# "The definitions" is the program linked into one file: each
# `require_relative` of a file not yet loaded is replaced by that file's
# definitions, the contract annotations are replaced by `nil`, and the entry
# file's other top-level statements are left out. A contract is about the state
# the definitions leave, not about what the entry file goes on to do with them.
#
# Anything that cannot be linked or stated faithfully is declined with a reason,
# never approximated.
require "prism"
require_relative "sig_types"

module ContractExtract
  # Integer literals that stand for the arguments. Each is far outside anything
  # a program writes by hand; `extract` refuses a program that contains one.
  SENTINELS = (0...16).map { |i| 7_000_000_000_000_000_000_000_000_001 + (i * 1_000_000) }.freeze

  STRING_SENTINELS = (0...16).map { |i| "contract-arg-#{i}-q7v3" }.freeze

  RUNTIME_MARK = "ruby-lean: contracts-runtime"

  # The one Array type an argument may have, as the type-soundness book's type.
  # Its sentinel is an Integer, and the argument is the Array literal holding
  # it, `[sentinel]`; a test replaces the sentinel with a list of elements.
  INT_ARRAY = { "tag" => "arrayOf", "elem" => { "tag" => "int" } }.freeze

  # The types of a leaf, as the Lean type it is quantified over.
  LEAVES = {
    { "tag" => "int" } => "Int",
    { "tag" => "cls", "name" => "String" } => "String",
    INT_ARRAY => "IntArray"
  }.freeze

  RESULT = "contract_result__"
  RECEIVER = "$contract_recv__"

  # A reason a program or a contract is declined.
  class Unsupported < StandardError; end

  Edit = Struct.new(:start, :finish, :text)

  # One contract, as the prover needs it.
  Contract = Struct.new(
    :id, :owner, :method_name, :kind, :file, :line, :params, :types, :returns, :leaves, :arguments,
    :pre_source, :post_source, :modifies_source, :invariants, :pre_program, :post_program,
    :setup_program, :call_program, :typed, :warnings,
    keyword_init: true
  ) do
    def to_h
      super.transform_keys { |k| k == :method_name ? "method" : k.to_s }
    end
  end

  # What `extract` returns.
  Result = Struct.new(:entry, :files, :dropped, :contracts, :declined, :definitions, :signed,
                      :ivar_writes, keyword_init: true) do
    def to_h
      {
        "entry" => entry, "files" => files, "dropped" => dropped,
        "contracts" => contracts.map(&:to_h), "declined" => declined, "definitions" => definitions,
        "signed_definitions" => signed, "ivar_writes" => ivar_writes,
        "sentinels" => SENTINELS.map(&:to_s), "string_sentinels" => STRING_SENTINELS
      }
    end
  end

  # With `root`, every file the program loads must lie under it, and paths in
  # messages are relative to it: what a server that extracts uploaded programs
  # needs, so that a program cannot make it read, or report on, other files.
  def self.extract(entry, root: nil)
    Linker.new(root: root).run(entry)
  end

  # Is `node` a receiverless call named `name` that carries a block?
  def self.block_call?(node, *names)
    node.is_a?(Prism::CallNode) && node.receiver.nil? && names.include?(node.name) &&
      node.block.is_a?(Prism::BlockNode)
  end

  # `sig { … }`, including a chained `.checked(…)`.
  def self.sig_call?(node)
    return false unless node.is_a?(Prism::CallNode)
    return true if block_call?(node, :sig)

    node.receiver ? sig_call?(node.receiver) : false
  end

  # `extend T::Sig`, `extend Contracts`, and the same with `include`.
  def self.annotation_mixin?(node)
    return false unless node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[extend include].include?(node.name)

    args = node.arguments&.arguments || []
    args.length == 1 && ["T::Sig", "Contracts"].include?(args[0].slice)
  end

  # A `require "sorbet-runtime"`.
  def self.sorbet_require?(node)
    node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :require &&
      node.arguments&.arguments&.length == 1 && node.arguments.arguments[0].is_a?(Prism::StringNode) &&
      node.arguments.arguments[0].unescaped == "sorbet-runtime"
  end

  # Collects the annotations inside a statement. An annotation that is not the
  # last statement of its body is deleted, since its value is discarded; a last
  # one becomes `nil`, which is what it returns when its check passes.
  class Stripper < Prism::Visitor
    attr_reader :edits

    # `keep_sigs`: leave the `sig`s, for the type checker's reading of the program.
    def initialize(keep_sigs: false)
      @edits = []
      @keep_sigs = keep_sigs
      super()
    end

    def visit_statements_node(node)
      node.body.each_with_index do |child, i|
        if annotation?(child)
          text = i == node.body.length - 1 ? "nil" : ""
          @edits << Edit.new(child.location.start_offset, child.location.end_offset, text)
        else
          child.accept(self)
        end
      end
    end

    def visit_call_node(node)
      if annotation?(node)
        @edits << Edit.new(node.location.start_offset, node.location.end_offset, "nil")
      else
        super
      end
    end

    private

    def annotation?(node)
      (!@keep_sigs && ContractExtract.sig_call?(node)) || ContractExtract.annotation_mixin?(node) ||
        ContractExtract.block_call?(node, :pre, :post, :modifies, :invariant)
    end
  end

  # The instance variables written outside an `initialize`, and the calls that can
  # write one by name: a typed statement about objects assumes that two arguments
  # of the same class are two objects, which is safe only when nothing after
  # `initialize` writes a field.
  class IvarWrites < Prism::Visitor
    WRITES = [Prism::InstanceVariableWriteNode, Prism::InstanceVariableOperatorWriteNode,
              Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode,
              Prism::InstanceVariableTargetNode].freeze

    attr_reader :found

    def initialize
      @found = []
      @method = nil
      super
    end

    def visit_def_node(node)
      outer = @method
      @method = node.name.to_s
      super
    ensure
      @method = outer
    end

    def visit_call_node(node)
      @found << [@method || "(class body)", node.location.start_line] if node.name == :instance_variable_set
      super
    end

    WRITES.each do |klass|
      define_method(:"visit_#{klass.name.split("::").last.gsub(/(?<!^)([A-Z])/, '_\\1').downcase}") do |node|
        @found << [@method || "(class body)", node.location.start_line] unless @method == "initialize"
        super(node)
      end
    end
  end

  # Checks that a contract's body mentions nothing but its own parameters.
  class SelfReference < Prism::Visitor
    PURE = %i[
      + - * / % ** == != < <= > >= <=> ! & | ^ << >> -@ +@ abs even? odd? zero? positive? negative?
      is_a? kind_of? instance_of? nil? between? clamp min max divmod fdiv pred succ gcd lcm
      bit_length digits size length empty? include? first last sum all? any? none? count
      to_i to_s to_a eql? equal? floor ceil round truncate pow
    ].freeze

    attr_reader :problems, :warnings, :selves, :constants

    # `allow_self`: `self` is allowed, and its occurrences are collected.
    def initialize(allow_self: false)
      @problems = []
      @warnings = []
      @allow_self = allow_self
      @selves = []
      @constants = []
      super()
    end

    def visit_constant_read_node(node)
      @constants << node
    end

    def visit_constant_path_node(node)
      root = node
      root = root.parent while root.is_a?(Prism::ConstantPathNode) && root.parent
      @constants << root if root.is_a?(Prism::ConstantReadNode)
    end

    def visit_call_node(node)
      if node.receiver.nil?
        @problems << "calls `#{node.name}` with no receiver; a contract may mention only its block's parameters"
      elsif !PURE.include?(node.name) && !node.receiver.is_a?(Prism::ConstantReadNode)
        @warnings << "calls `#{node.name}`, which may have side effects"
      end
      super
    end

    def visit_instance_variable_read_node(node)
      @problems << "reads #{node.name}; a contract may mention only its block's parameters"
    end

    def visit_self_node(node)
      if @allow_self
        @selves << node
      else
        @problems << "mentions self; a contract may mention only its block's parameters"
      end
    end

    %i[yield return break next redo retry].each do |kind|
      define_method(:"visit_#{kind}_node") do |_node|
        @problems << "uses `#{kind}`"
      end
    end
  end

  # Links the files and collects the contracts.
  class Linker
    def initialize(root: nil)
      @root = root && File.realpath(root)
      @loaded = []
      @files = []
      @dropped = []
      @contracts = []
      @declined = []
      @toplevel = []
      @classes = []
      @constructors = {}
      @signed = []
      @ivar_writes = []
    end

    def run(entry)
      path = File.realpath(entry)
      raise Unsupported, "#{entry} is not under the program's root" unless inside_root?(path)

      definitions = link(path, entry: true)
      check_sentinels!
      contracts = @contracts.each_with_index.filter_map do |c, i|
        finish(c, i, definitions)
      rescue Unsupported => e
        @declined << { "method" => c[:name], "file" => c[:file], "line" => c[:line], "reason" => e.message }
        nil
      end
      Result.new(
        entry: path, files: @files, dropped: @dropped, contracts: contracts,
        declined: @declined, definitions: definitions, signed: @signed.reject(&:empty?).join("\n"),
        ivar_writes: @ivar_writes
      )
    end

    private

    def parse(path)
      result = Prism.parse_file(path)
      raise Unsupported, "#{path}: does not parse: #{result.errors.map(&:message).join("; ")}" unless result.success?

      result.value
    end

    # The definitions `path` contributes, as Ruby source, with every file it
    # loads inlined where it loads it.
    def link(path, entry: false)
      @loaded << path
      @files << path
      source = File.binread(path)
      return "" if source.include?(RUNTIME_MARK)

      program = parse(path)
      parts = program.statements.body.map { |stmt| statement(stmt, path, source, entry) }
      parts.compact.reject(&:empty?).join("\n")
    end

    def statement(stmt, path, source, entry)
      if stmt.is_a?(Prism::CallNode) && stmt.receiver.nil? && stmt.name == :require_relative
        return load_relative(stmt, path)
      end
      return nil if ContractExtract.sorbet_require?(stmt) || ContractExtract.annotation_mixin?(stmt)
      return keep(stmt, path, source) if definition?(stmt)
      raise Unsupported, "#{rel(path)}:#{stmt.location.start_line}: a required file may only define things" unless entry

      @dropped << { "file" => path, "line" => stmt.location.start_line, "source" => first_line(stmt.slice) }
      nil
    end

    def definition?(stmt)
      case stmt
      when Prism::ClassNode, Prism::ModuleNode, Prism::DefNode, Prism::ConstantWriteNode,
           Prism::ConstantPathWriteNode
        true
      when Prism::CallNode
        stmt.receiver.nil? && stmt.name == :require
      else
        false
      end
    end

    def load_relative(stmt, path)
      args = stmt.arguments&.arguments || []
      unless args.length == 1 && args[0].is_a?(Prism::StringNode)
        raise Unsupported, "#{rel(path)}:#{stmt.location.start_line}: require_relative of a computed path"
      end

      target = File.expand_path(args[0].unescaped, File.dirname(path))
      target += ".rb" unless target.end_with?(".rb")
      unless inside_root?(target)
        raise Unsupported, "#{rel(path)}:#{stmt.location.start_line}: require_relative of a file outside the " \
                           "program's root"
      end
      unless File.file?(target)
        raise Unsupported,
              "#{rel(path)}:#{stmt.location.start_line}: require_relative cannot find #{rel(target)}"
      end

      target = File.realpath(target)
      unless inside_root?(target)
        raise Unsupported, "#{rel(path)}:#{stmt.location.start_line}: require_relative of a file outside the " \
                           "program's root"
      end

      # CRuby loads a file once; a second require_relative (or a cycle) is a no-op.
      return nil if @loaded.include?(target)

      link(target)
    end

    def keep(stmt, path, source)
      case stmt
      when Prism::ClassNode, Prism::ModuleNode
        path_node = stmt.constant_path
        path_node = path_node.parent while path_node.is_a?(Prism::ConstantPathNode) && path_node.parent
        @toplevel << path_node.name.to_s if path_node.respond_to?(:name)
      when Prism::ConstantWriteNode then @toplevel << stmt.name.to_s
      end
      collect_contracts(stmt, path, [])
      writes = IvarWrites.new
      stmt.accept(writes)
      @ivar_writes.concat(writes.found.map { |m, line| { "method" => m, "file" => path, "line" => line } })
      # The same definitions with their `sig`s, in the same order: `link` inlines a
      # loaded file where it is loaded, which is the order these calls come in.
      signed = Stripper.new(keep_sigs: true)
      stmt.accept(signed)
      @signed << apply(source, stmt.location.start_offset, stmt.location.end_offset, signed.edits)
      stripper = Stripper.new
      stmt.accept(stripper)
      apply(source, stmt.location.start_offset, stmt.location.end_offset, stripper.edits)
    end

    def apply(source, from, to, edits)
      out = +""
      pos = from
      edits.sort_by(&:start).each do |e|
        out << source.byteslice(pos, e.start - pos) << e.text
        pos = e.finish
      end
      out << source.byteslice(pos, to - pos)
      out.force_encoding(Encoding::UTF_8)
    end

    # Walk class and module bodies in order; a `sig`, `pre`, `post` or `modifies` attaches
    # to the next `def` in the same body.
    def collect_contracts(node, path, nesting)
      case node
      when Prism::ClassNode, Prism::ModuleNode
        inner = nesting + [node.constant_path.slice]
        @classes << inner.join("::") if node.is_a?(Prism::ClassNode)
        body = node.body.is_a?(Prism::StatementsNode) ? node.body.body : []
        pending = {}
        body.each do |stmt|
          pending = annotate(stmt, path, inner, node.is_a?(Prism::ModuleNode), pending)
          collect_contracts(stmt, path, inner) if stmt.is_a?(Prism::ClassNode) || stmt.is_a?(Prism::ModuleNode)
        end
      end
    end

    def annotate(stmt, path, nesting, in_module, pending)
      if ContractExtract.sig_call?(stmt)
        pending.merge(sig: stmt)
      elsif ContractExtract.block_call?(stmt, :pre, :post, :modifies)
        key = stmt.name
        if pending[key]
          raise Unsupported,
                "#{rel(path)}:#{stmt.location.start_line}: two `#{key}` blocks for one method"
        end

        pending.merge(key => stmt)
      elsif stmt.is_a?(Prism::DefNode)
        if stmt.name == :initialize && !stmt.receiver && pending[:sig] && !in_module
          @constructors[nesting.join("::")] = { sig: pending[:sig], def: stmt, file: path }
        end
        if pending[:pre] || pending[:post] || pending[:modifies]
          @contracts << pending.merge(def: stmt, file: path, line: stmt.location.start_line,
                                      name: stmt.name.to_s, owner: nesting.join("::"), in_module: in_module,
                                      nesting: nesting)
        end
        {}
      else
        pending
      end
    end

    def invariants(defn)
      found = []
      visitor = Class.new(Prism::Visitor) do
        define_method(:visit_call_node) do |node|
          if ContractExtract.block_call?(node, :invariant)
            body = node.block.body
            found << { "line" => node.location.start_line, "source" => body ? body.slice : "nil" }
          end
          super(node)
        end
      end
      defn.accept(visitor.new)
      found
    end

    def finish(c, index, definitions)
      defn = c[:def]
      where = "#{rel(c[:file])}:#{c[:line]}"
      raise Unsupported, "#{where}: a contract needs a `sig` giving the argument types" unless c[:sig]

      params = method_params(defn, where)
      types, returns = read_sig(c[:sig], params, where)
      tys = types.map { |t| sig_type(t, c[:nesting], where) }
      ret = sig_type(returns, c[:nesting], "#{where}: the return type")
      receiver = receiver_for(c, defn, where)
      leaves = []
      args = params.zip(types).map { |name, type| arg_spec(type, name, c[:nesting], where, leaves) }
      check = type_check(ret, where)

      warnings = []
      pre_names, pre_body = block_parts(c[:pre], params, "pre", where, warnings)
      post_names, post_body = block_parts(c[:post], params + ["result"], "post", where, warnings)
      mod_names, mod_body = modifies_parts(c[:modifies], params, where, warnings)

      Contract.new(
        id: index, owner: c[:owner], method_name: c[:name], kind: defn.receiver ? "singleton" : "instance",
        file: c[:file], line: c[:line], params: params, types: types, returns: returns,
        leaves: leaves, arguments: args.map { |a| display(a, leaves) },
        pre_source: pre_body, post_source: post_body, modifies_source: mod_body, invariants: invariants(defn),
        pre_program: pre_program(definitions, pre_names, args, pre_body),
        post_program: post_program(definitions, receiver, c[:name], args, post_names, post_body, check),
        setup_program: setup_program(definitions, receiver, mod_names, args, mod_body),
        call_program: "#{RECEIVER}.#{c[:name]}(#{globals(args.length).join(", ")})\n",
        typed: typed(c, where, params, [types, tys], [returns, ret], leaves, receiver, definitions,
                     [pre_names, pre_body], [post_names, post_body]),
        warnings: warnings
      )
    end

    # A contract with an Array argument or result is stated with the type-soundness
    # book's `denM` instead (Books/Contracts/Denotation.lean): its arguments are
    # values in a machine, not built by a program. The programs here state its
    # parts; each binds its parameters to nil first, so that the desugarer reads
    # them as locals, and the prover drops those assignments again.
    #
    # A contract without an Array can be stated that way too, when its arguments
    # are Integers: `required` is false, and the prover uses this statement only
    # when asked to (`--typed`), since the program logic proves only this form.
    def typed(c, where, params, types, returns, leaves, receiver, definitions, pre, post)
      (types, tys), (returns, ret) = types, returns
      required = tys.any? { |t| SigTypes.array?(t) } || SigTypes.array?(ret)
      unless required
        if leaves.any? { |l| l["type"] == "IntArray" }
          raise Unsupported, "#{where}: a T::Array[Integer] may be a method's argument, not a constructor's"
        end
        return nil unless optionally_typed?(c, tys)
      end

      bad = types.zip(tys).find { |_, t| ![{ "tag" => "int" }, INT_ARRAY].include?(t) && !object_type?(t) }
      if bad
        raise Unsupported, "#{where}: with an Array argument or result, every argument must be an " \
                           "Integer, a T::Array[Integer] or an instance of the program's classes, not #{bad[0]}"
      end
      raise Unsupported, "#{where}: an Array argument needs a `def self.` method" unless c[:def].receiver
      raise Unsupported, "#{where}: `modifies` with an Array argument is not supported yet" if c[:modifies]

      call_args = params.each_index.map { |i| "__contract_a#{i}" }
      objects = params.each_index.filter_map do |i|
        { "index" => i, "param" => params[i], "class" => tys[i]["name"] } if object_type?(tys[i])
      end
      {
        "required" => required,
        "arguments" => tys.map { |t| object_type?(t) ? nil : SigTypes.lean(t) },
        "objects" => objects,
        "returns" => lean_type(ret, returns, where),
        "definitions" => "#{definitions}\n",
        "pre_params" => pre[0],
        "pre_program" => condition_program(*pre),
        "post_params" => post[0],
        "post_program" => condition_program(*post),
        "call_program" => condition_program(call_args, "#{receiver}.#{c[:name]}(#{call_args.join(", ")})")
      }
    end

    # Whether a contract without an Array can be stated the typed way as well:
    # each argument an Integer or an instance of one of the program's classes, a
    # `def self.` method, and no `modifies`. An object argument's type needs the
    # fields the type checker proves its `initialize` sets; the prover asks the
    # checker (`prover/types.py`), and states the contract the older way if it
    # cannot.
    def optionally_typed?(c, tys)
      tys.all? { |t| t == { "tag" => "int" } || object_type?(t) } && c[:def].receiver && !c[:modifies]
    end

    def object_type?(ty)
      ty["tag"] == "cls" && @constructors.key?(ty["name"])
    end

    # A sig type, read by the type-soundness book's reader (sig_types.rb), with
    # its class names resolved where the sig is written.
    def sig_type(text, nesting, where)
      SigTypes.read(text, where) { |name| resolve_class(name, nesting) }
    end

    def lean_type(ty, text, where)
      SigTypes.lean(ty)
    rescue Unsupported => e
      raise Unsupported, "#{where}: return type #{text}: #{e.message}"
    end

    # The Ruby test of a result's type, conjoined to the postcondition; nil for
    # `void`.
    def type_check(ty, where)
      SigTypes.ruby_check(ty, RESULT)
    rescue Unsupported => e
      raise Unsupported, "#{where}: #{e.message}"
    end

    def condition_program(names, body)
      [nils(names), "(#{body}\n)"].reject(&:empty?).join("\n") << "\n"
    end

    def nils(names)
      names.map { |n| "#{n} = nil" }.join("\n")
    end

    def method_params(defn, where)
      p = defn.parameters
      return [] if p.nil?

      extra = p.optionals.any? || p.rest || p.posts.any? || p.keywords.any? || p.keyword_rest || p.block
      raise Unsupported, "#{where}: only required positional parameters are supported" if extra
      unless p.requireds.all?(Prism::RequiredParameterNode)
        raise Unsupported, "#{where}: destructuring parameters are not supported"
      end

      p.requireds.map { |r| r.name.to_s }
    end

    # The argument types, in parameter order, and the return type.
    def read_sig(sig, params, where)
      body = sig
      body = body.receiver until ContractExtract.block_call?(body, :sig)
      stmts = body.block.body&.body || []
      raise Unsupported, "#{where}: cannot read the sig" unless stmts.length == 1

      returns, named = sig_chain(stmts[0], where)
      unless named.keys == params
        raise Unsupported, "#{where}: the sig's parameters #{named.keys} are not the method's #{params}"
      end

      [params.map { |name| named[name] }, returns]
    end

    # The Ruby expression that builds an argument of `type` (its source text),
    # adding its leaves.
    def arg_spec(type, name, nesting, where, leaves, seen = [])
      ty = sig_type(type, nesting, where)
      leaf = LEAVES[ty]
      if leaf
        i = leaves.length
        raise Unsupported, "#{where}: at most #{SENTINELS.length} argument values" if i >= SENTINELS.length

        sentinel = leaf == "String" ? STRING_SENTINELS[i] : SENTINELS[i].to_s
        leaves << { "name" => name, "type" => leaf, "sentinel" => sentinel }
        return { "Int" => sentinel, "String" => %("#{sentinel}"), "IntArray" => "[#{sentinel}]" }[leaf]
      end

      cls = ty["tag"] == "cls" && @classes.include?(ty["name"]) ? ty["name"] : nil
      unless cls
        raise Unsupported, "#{where}: argument `#{name}` has type #{type}; an argument may be an Integer, a " \
                           "String, a T::Array[Integer], or an instance of a class the program defines"
      end
      raise Unsupported, "#{where}: #{cls} is built from itself" if seen.include?(cls)

      ctor = @constructors[cls]
      raise Unsupported, "#{where}: #{cls}#initialize has no `sig`, so there is no way to build one" unless ctor

      cwhere = "#{rel(ctor[:file])}:#{ctor[:def].location.start_line}"
      cparams = method_params(ctor[:def], cwhere)
      ctypes, = read_sig(ctor[:sig], cparams, cwhere)
      parts = cparams.zip(ctypes).map do |pn, pt|
        arg_spec(pt, "#{name}_#{pn}", cls.split("::"), where, leaves, seen + [cls])
      end
      "#{cls}.new(#{parts.join(", ")})"
    end

    # The class `name` denotes when written inside `nesting`: Ruby's lexical
    # lookup, innermost scope first, among the classes the program defines.
    def resolve_class(name, nesting)
      segments = nesting.flat_map { |n| n.split("::") }
      segments.length.downto(0) do |i|
        candidate = (segments.first(i) + [name]).join("::")
        return candidate if @classes.include?(candidate)
      end
      nil
    end

    # An argument's expression with its leaves' names in place of the sentinels.
    def display(expr, leaves)
      leaves.reduce(expr) do |text, leaf|
        literal = case leaf["type"]
                  when "Int" then leaf["sentinel"]
                  when "IntArray" then "[#{leaf["sentinel"]}]"
                  else %("#{leaf["sentinel"]}")
                  end
        text.sub(literal, leaf["name"])
      end
    end

    def sig_chain(call, where)
      raise Unsupported, "#{where}: cannot read the sig" unless call.is_a?(Prism::CallNode)

      returns =
        case call.name
        when :void then "void"
        when :returns then call.arguments&.arguments&.first&.slice
        else raise Unsupported, "#{where}: cannot read the sig"
        end
      named = {}
      if (params = call.receiver)
        unless params.is_a?(Prism::CallNode) && params.name == :params
          raise Unsupported,
                "#{where}: cannot read the sig"
        end

        args = params.arguments&.arguments || []
        hash = args.first
        unless args.length == 1 && (hash.is_a?(Prism::KeywordHashNode) || hash.is_a?(Prism::HashNode)) &&
               hash.elements.all? { |a| a.is_a?(Prism::AssocNode) && a.key.is_a?(Prism::SymbolNode) }
          raise Unsupported, "#{where}: the sig's `params` must name each parameter, as in " \
                             "`params(x: Integer)`"
        end

        hash.elements.each do |assoc|
          named[assoc.key.unescaped] = assoc.value.slice
        end
      end
      [returns, named]
    end

    def receiver_for(c, defn, where)
      if defn.receiver
        unless defn.receiver.is_a?(Prism::SelfNode)
          raise Unsupported, "#{where}: only `def self.` singleton methods are supported"
        end

        c[:owner]
      else
        raise Unsupported, "#{where}: an instance method of a module has no receiver to call it on" if c[:in_module]

        "#{c[:owner]}.new"
      end
    end

    # The block's parameter names and its body's source. A missing block is
    # `true`, with the method's own parameter names.
    def block_parts(call, defaults, kind, where, warnings, allow_self: false)
      return [defaults, "true"] if call.nil?

      arity = defaults.length
      block = call.block
      params = block.parameters&.parameters
      names = params ? params.requireds.map { |r| r.name.to_s } : []
      if params && (params.optionals.any? || params.rest || params.keywords.any? || params.block)
        raise Unsupported, "#{where}: the #{kind} block may only take plain parameters"
      end
      unless names.length == arity
        raise Unsupported,
              "#{where}: the #{kind} block takes #{names.length} parameters, expected #{arity}"
      end

      body = block.body
      raise Unsupported, "#{where}: the #{kind} block is empty" if body.nil?

      check = SelfReference.new(allow_self: allow_self)
      body.accept(check)
      raise Unsupported, "#{where}: the #{kind} block #{check.problems.first}" if check.problems.any?

      warnings.concat(check.warnings.uniq.map { |w| "#{kind}: #{w}" })
      return [names, body.slice] unless allow_self

      [names, body, check]
    end

    # The `modifies` block's parameter names and its Array, with `self` written
    # as the receiver. A missing block is the empty Array.
    def modifies_parts(call, params, where, warnings)
      return [params, "[]"] if call.nil?

      names, body, check = block_parts(call, params, "modifies", where, warnings, allow_self: true)
      list = body.body.length == 1 ? body.body[0] : nil
      unless list.is_a?(Prism::ArrayNode)
        raise Unsupported, "#{where}: the modifies block must be one Array literal, `[…]`"
      end

      check.constants.each do |const|
        next if @toplevel.include?(const.name.to_s)

        raise Unsupported, "#{where}: the modifies block reads `#{const.slice}`, which is not defined at the " \
                           "top level; constants in it are read there, so write the full path"
      end
      edits = check.selves.map { |n| Edit.new(n.location.start_offset, n.location.end_offset, RECEIVER) }
      text = list.slice.dup.force_encoding(Encoding::BINARY)
      base = list.location.start_offset
      edits.sort_by(&:start).reverse_each do |e|
        text[(e.start - base)...(e.finish - base)] = e.text
      end
      [names, text.force_encoding(Encoding::UTF_8)]
    end

    def pre_program(definitions, names, args, body)
      [definitions, binds(names, args), "(#{body}\n)"].reject(&:empty?).join("\n") << "\n"
    end

    def post_program(definitions, receiver, name, args, names, body, check)
      temps = args.each_index.map { |i| "contract_arg_#{i}__" }
      call = "#{RESULT} = #{receiver}.#{name}(#{temps.join(", ")})"
      test = check ? "(#{check}) && (#{body}\n)" : "(#{body}\n)"
      [definitions, binds(temps, args), call, binds(names, temps + [RESULT]), test]
        .reject(&:empty?).join("\n") << "\n"
    end

    def globals(count)
      (0...count).map { |i| "$contract_arg_#{i}__" }
    end

    def setup_program(definitions, receiver, names, args, list)
      [definitions, "#{RECEIVER} = #{receiver}", binds(globals(args.length), args), binds(names, globals(args.length)),
       list].reject(&:empty?).join("\n") << "\n"
    end

    def binds(names, values)
      names.zip(values).map { |n, v| "#{n} = #{v}" }.join("\n")
    end

    def check_sentinels!
      @files.each do |f|
        text = File.binread(f)
        hit = (SENTINELS.map(&:to_s) + STRING_SENTINELS).find { |s| text.include?(s) }
        raise Unsupported, "#{rel(f)} contains the literal #{hit}, which the prover reserves" if hit
      end
    end

    def first_line(text)
      line = text.lines.first.to_s.chomp
      text.lines.length > 1 ? "#{line} …" : line
    end

    def inside_root?(path)
      @root.nil? || path == @root || path.start_with?("#{@root}/")
    end

    def rel(path)
      relative = Pathname.new(path).relative_path_from(@root ? Pathname.new(@root) : Pathname.pwd).to_s
      relative.start_with?("../") ? path : relative
    rescue ArgumentError
      path
    end
  end
end
