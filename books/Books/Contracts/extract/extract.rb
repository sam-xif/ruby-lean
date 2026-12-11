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
# The arguments are integer literals chosen not to occur anywhere else
# (`SENTINELS`), so a later stage can replace them with variables.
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

module ContractExtract
  # Integer literals that stand for the arguments. Each is far outside anything
  # a program writes by hand; `extract` refuses a program that contains one.
  SENTINELS = (0...16).map { |i| 7_000_000_000_000_000_000_000_000_001 + (i * 1_000_000) }.freeze

  RUNTIME_MARK = "ruby-lean: contracts-runtime"

  # Sorbet types an argument may have, as the Lean type it is quantified over.
  ARG_TYPES = { "Integer" => "Int" }.freeze

  # Return types, as a Ruby test of the result conjoined to the postcondition.
  RETURN_CHECKS = {
    "Integer" => "%<r>s.is_a?(Integer)",
    "T::Boolean" => "(%<r>s == true || %<r>s == false)",
    "NilClass" => "%<r>s.nil?"
  }.freeze

  RESULT = "contract_result__"
  RECEIVER = "$contract_recv__"

  # A reason a program or a contract is declined.
  class Unsupported < StandardError; end

  Edit = Struct.new(:start, :finish, :text)

  # One contract, as the prover needs it.
  Contract = Struct.new(
    :id, :owner, :method_name, :kind, :file, :line, :params, :types, :returns,
    :pre_source, :post_source, :modifies_source, :invariants, :pre_program, :post_program,
    :setup_program, :call_program, :warnings,
    keyword_init: true
  ) do
    def to_h
      super.transform_keys { |k| k == :method_name ? "method" : k.to_s }
    end
  end

  # What `extract` returns.
  Result = Struct.new(:entry, :files, :dropped, :contracts, :declined, :definitions, keyword_init: true) do
    def to_h
      {
        "entry" => entry, "files" => files, "dropped" => dropped,
        "contracts" => contracts.map(&:to_h), "declined" => declined, "definitions" => definitions,
        "sentinels" => SENTINELS.map(&:to_s)
      }
    end
  end

  def self.extract(entry)
    Linker.new.run(entry)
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

    def initialize
      @edits = []
      super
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
      ContractExtract.sig_call?(node) || ContractExtract.annotation_mixin?(node) ||
        ContractExtract.block_call?(node, :pre, :post, :modifies, :invariant)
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
    def initialize
      @loaded = []
      @files = []
      @dropped = []
      @contracts = []
      @declined = []
      @toplevel = []
    end

    def run(entry)
      path = File.realpath(entry)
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
        declined: @declined, definitions: definitions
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
      unless File.file?(target)
        raise Unsupported,
              "#{rel(path)}:#{stmt.location.start_line}: require_relative cannot find #{target}"
      end

      target = File.realpath(target)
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
        if pending[:pre] || pending[:post] || pending[:modifies]
          @contracts << pending.merge(def: stmt, file: path, line: stmt.location.start_line,
                                      name: stmt.name.to_s, owner: nesting.join("::"), in_module: in_module)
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
      receiver = receiver_for(c, defn, where)
      raise Unsupported, "#{where}: at most #{SENTINELS.length} arguments" if params.length > SENTINELS.length

      warnings = []
      pre_names, pre_body = block_parts(c[:pre], params, "pre", where, warnings)
      post_names, post_body = block_parts(c[:post], params + ["result"], "post", where, warnings)
      mod_names, mod_body = modifies_parts(c[:modifies], params, where, warnings)
      args = SENTINELS.first(params.length)

      Contract.new(
        id: index, owner: c[:owner], method_name: c[:name], kind: defn.receiver ? "singleton" : "instance",
        file: c[:file], line: c[:line], params: params, types: types, returns: returns,
        pre_source: pre_body, post_source: post_body, modifies_source: mod_body, invariants: invariants(defn),
        pre_program: pre_program(definitions, pre_names, args, pre_body),
        post_program: post_program(definitions, receiver, c[:name], args, post_names, post_body, returns),
        setup_program: setup_program(definitions, receiver, mod_names, args, mod_body),
        call_program: "#{RECEIVER}.#{c[:name]}(#{args.join(", ")})\n",
        warnings: warnings
      )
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

      types = params.map do |name|
        ARG_TYPES.fetch(named[name]) do
          raise Unsupported,
                "#{where}: argument `#{name}` has type #{named[name]}; only Integer arguments are supported"
        end
      end
      [types, returns]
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

        hash = params.arguments&.arguments&.first
        (hash&.elements || []).each do |assoc|
          named[assoc.key.unescaped] = assoc.value.slice
        end
      end
      unless returns == "void" || RETURN_CHECKS.key?(returns)
        raise Unsupported, "#{where}: return type #{returns} is not supported"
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

      warnings.concat(check.warnings.map { |w| "#{kind}: #{w}" })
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

    def post_program(definitions, receiver, name, args, names, body, returns)
      call = "#{RESULT} = #{receiver}.#{name}(#{args.join(", ")})"
      check = RETURN_CHECKS[returns]
      test = check ? "(#{format(check, r: RESULT)}) && (#{body}\n)" : "(#{body}\n)"
      [definitions, call, binds(names, args + [RESULT]), test].reject(&:empty?).join("\n") << "\n"
    end

    def setup_program(definitions, receiver, names, args, list)
      [definitions, "#{RECEIVER} = #{receiver}", binds(names, args), list].reject(&:empty?).join("\n") << "\n"
    end

    def binds(names, values)
      names.zip(values).map { |n, v| "#{n} = #{v}" }.join("\n")
    end

    def check_sentinels!
      @files.each do |f|
        text = File.binread(f)
        hit = SENTINELS.find { |s| text.include?(s.to_s) }
        raise Unsupported, "#{rel(f)} contains the literal #{hit}, which the prover reserves" if hit
      end
    end

    def first_line(text)
      line = text.lines.first.to_s.chomp
      text.lines.length > 1 ? "#{line} …" : line
    end

    def rel(path)
      Pathname.new(path).relative_path_from(Pathname.pwd).to_s
    rescue ArgumentError
      path
    end
  end
end
