# frozen_string_literal: true

# Unit tests for the contract extractor and the CRuby runtime.
#
#   ruby books/Books/Contracts/extract/test/test_extract.rb
require "minitest/autorun"
require "tmpdir"
require "json"
require_relative "../extract"

RUNTIME = File.expand_path("../../runtime/contracts.rb", __dir__)

class TestExtract < Minitest::Test
  def with_files(files)
    Dir.mktmpdir do |dir|
      files.each do |name, text|
        path = File.join(dir, name)
        FileUtils.mkdir_p(File.dirname(path))
        File.write(path, text)
      end
      yield dir
    end
  end

  def extract(files, entry = "main.rb")
    with_files(files) { |dir| ContractExtract.extract(File.join(dir, entry)).to_h }
  end

  POWER = <<~RUBY
    require "sorbet-runtime"
    require_relative "contracts"
    class Power
      extend T::Sig
      extend Contracts

      sig { params(b: Integer, n: Integer).returns(Integer) }
      pre { |_b, n| n >= 0 }
      post { |b, n, r| r == b**n }
      def self.power(b, n)
        r = 1
        n.times do
          invariant { r.is_a?(Integer) }
          r *= b
        end
        r
      end

      def helper; end
    end
    puts Power.power(2, 3)
  RUBY

  def test_a_contract_and_its_programs
    r = extract("main.rb" => POWER, "contracts.rb" => File.read(RUNTIME))
    assert_equal 1, r["contracts"].length
    c = r["contracts"][0]
    assert_equal %w[Power power singleton Integer], [c["owner"], c["method"], c["kind"], c["returns"]]
    assert_equal %w[b n], c["params"]
    assert_equal %w[Integer Integer], c["types"]
    assert_equal(%w[b n].zip(ContractExtract::SENTINELS).map do |n, v|
      { "name" => n, "type" => "Int", "sentinel" => v.to_s }
    end,
                 c["leaves"])
    assert_equal "n >= 0", c["pre_source"]
    assert_equal "r == b**n", c["post_source"]
    assert_equal [{ "line" => 13, "source" => "r.is_a?(Integer)" }], c["invariants"]
    s0, s1 = ContractExtract::SENTINELS
    assert c["pre_program"].end_with?("_b = #{s0}\nn = #{s1}\n(n >= 0\n)\n")
    assert_includes c["post_program"], "contract_arg_0__ = #{s0}\ncontract_arg_1__ = #{s1}\n"
    assert_includes c["post_program"], "contract_result__ = Power.power(contract_arg_0__, contract_arg_1__)"
    assert_includes c["post_program"], "(contract_result__.is_a?(Integer)) && (r == b**n\n)"
    assert_equal [{ "file" => r["files"][0], "line" => 21, "source" => "puts Power.power(2, 3)" }], r["dropped"]
  end

  def test_annotations_are_removed_from_the_definitions
    d = extract("main.rb" => POWER, "contracts.rb" => File.read(RUNTIME))["definitions"]
    %w[sig pre post invariant extend sorbet-runtime Contracts puts].each { |w| refute_includes d, w }
    assert_includes d, "def self.power(b, n)"
    assert_match(/n\.times do\s+r \*= b/, d)
  end

  def test_the_definitions_run_under_cruby
    r = extract("main.rb" => POWER, "contracts.rb" => File.read(RUNTIME))
    c = r["contracts"][0]
    s0, s1 = ContractExtract::SENTINELS
    program = c["post_program"].sub(s0.to_s, "3").gsub(s1.to_s, "4").gsub(s0.to_s, "3")
    assert_equal true, TOPLEVEL_BINDING.eval(program)
  end

  def test_require_relative_loads_once_and_follows_cycles
    files = {
      "main.rb" => "require_relative \"lib/a\"\nrequire_relative \"lib/b\"\n",
      "lib/a.rb" => "require_relative \"b\"\nclass A; end\n",
      "lib/b.rb" => "require_relative \"./a.rb\"\nclass B; end\n"
    }
    r = extract(files)
    assert_equal(%w[main.rb a.rb b.rb], r["files"].map { |f| File.basename(f) })
    assert_equal "class B; end\nclass A; end", r["definitions"]
  end

  def test_a_required_file_may_only_define
    files = { "main.rb" => "require_relative \"lib\"\n", "lib.rb" => "class A; end\nputs 1\n" }
    e = assert_raises(ContractExtract::Unsupported) { extract(files) }
    assert_match(/may only define things/, e.message)
  end

  def test_computed_and_missing_require_relative_are_declined
    assert_raises(ContractExtract::Unsupported) { extract("main.rb" => "require_relative \"x\" + \"y\"\n") }
    e = assert_raises(ContractExtract::Unsupported) { extract("main.rb" => "require_relative \"nowhere\"\n") }
    assert_match(/cannot find/, e.message)
  end

  def test_a_root_confines_what_is_loaded
    Dir.mktmpdir do |outside|
      File.write(File.join(outside, "secret.rb"), "class S; end\n")
      with_files("main.rb" => "require_relative \"#{File.join(outside, "secret")}\"\n",
                 "ok.rb" => "require_relative \"lib/a\"\n", "lib/a.rb" => "class A; end\n") do |dir|
        e = assert_raises(ContractExtract::Unsupported) do
          ContractExtract.extract(File.join(dir, "main.rb"), root: dir)
        end
        assert_includes e.message, "outside the program's root"
        refute_includes e.message, outside
        r = ContractExtract.extract(File.join(dir, "ok.rb"), root: dir).to_h
        assert_equal 2, r["files"].length
        e = assert_raises(ContractExtract::Unsupported) do
          ContractExtract.extract(File.join(outside, "secret.rb"), root: dir)
        end
        assert_includes e.message, "not under the program's root"
      end
    end
  end

  def test_a_program_that_does_not_parse
    e = assert_raises(ContractExtract::Unsupported) { extract("main.rb" => "class\n") }
    assert_match(/does not parse/, e.message)
  end

  def test_a_sentinel_in_the_source_is_refused
    e = assert_raises(ContractExtract::Unsupported) do
      extract("main.rb" => "X = #{ContractExtract::SENTINELS[3]}\n")
    end
    assert_match(/reserves/, e.message)
  end

  def contract_in(body, sig: "sig { params(x: Integer).returns(Integer) }", kind: "class")
    <<~RUBY
      #{kind} K
        #{sig}
        #{body}
      end
    RUBY
  end

  def declined(src)
    r = extract("main.rb" => src)
    assert_empty r["contracts"]
    r["declined"].map { |d| d["reason"] }.join("\n")
  end

  def test_declines
    {
      "needs a `sig`" => contract_in("pre { |x| x > 0 }\n  def self.f(x) = x", sig: ""),
      "an argument may be an Integer, a String" => contract_in("pre { |x| true }\n  def self.f(x) = x",
                                                               sig: "sig { params(x: Float).returns(Integer) }"),
      "cannot read the type T.untyped" => contract_in("pre { |x| true }\n  def self.f(x) = x",
                                                      sig: "sig { params(x: Integer).returns(T.untyped) }"),
      "cannot read the type T.any(Integer, String, Symbol)" =>
        contract_in("pre { |x| true }\n  def self.f(x) = x",
                    sig: "sig { params(x: Integer).returns(T.any(Integer, String, Symbol)) }"),
      "Nope in T.nilable(Nope) is not a class" =>
        contract_in("pre { |x| true }\n  def self.f(x) = x",
                    sig: "sig { params(x: Integer).returns(T.nilable(Nope)) }"),
      "sig's parameters" => contract_in("pre { |x| true }\n  def self.f(y) = y"),
      "required positional" => contract_in("pre { |x| true }\n  def self.f(x = 1) = x"),
      "takes 2 parameters, expected 1" => contract_in("pre { |x, y| true }\n  def self.f(x) = x"),
      "reads @v" => contract_in("pre { |x| @v }\n  def self.f(x) = x"),
      "mentions self" => contract_in("pre { |x| self }\n  def self.f(x) = x"),
      "with no receiver" => contract_in("pre { |x| g(x) }\n  def self.f(x) = x"),
      "uses `return`" => contract_in("pre { |x| return true }\n  def self.f(x) = x"),
      "no receiver to call it on" => contract_in("pre { |x| true }\n  def f(x) = x", kind: "module"),
      "plain parameters" => contract_in("pre { |x, *y| true }\n  def self.f(x) = x"),
      "the pre block is empty" => contract_in("pre { |x| }\n  def self.f(x) = x"),
      "cannot read the sig" => contract_in("pre { |x| true }\n  def self.f(x) = x", sig: "sig { 1; 2 }"),
      "must name each parameter" => contract_in("pre { |x| true }\n  def self.f(x) = x",
                                                sig: "sig { params(Integer).returns(Integer) }"),
      "one Array literal" => contract_in("modifies { |x| K::LOG }\n  def self.f(x) = x"),
      "not defined at the top level" => contract_in("modifies { |x| [LOG] }\n  def self.f(x) = x"),
      "the modifies block reads @v" => contract_in("modifies { |x| [@v] }\n  def self.f(x) = x")
    }.each do |reason, src|
      assert_includes declined(src), reason, src
    end
  end

  def test_two_modifies_blocks_are_refused
    e = assert_raises(ContractExtract::Unsupported) do
      extract("main.rb" => contract_in("modifies { |x| [] }\n  modifies { |x| [] }\n  def self.f(x) = x"))
    end
    assert_match(/two `modifies` blocks/, e.message)
  end

  TALLY = <<~RUBY
    class K
      LOG = []

      sig { params(x: Integer).returns(Integer) }
      modifies { |_x| [K::LOG] }
      def self.f(x)
        LOG.push(x)
        x
      end
    end
  RUBY

  def test_modifies_programs
    c = extract("main.rb" => TALLY)["contracts"][0]
    s0 = ContractExtract::SENTINELS[0]
    assert_equal "[K::LOG]", c["modifies_source"]
    assert_equal %w[true true], [c["pre_source"], c["post_source"]]
    want = "$contract_recv__ = K\n$contract_arg_0__ = #{s0}\n_x = $contract_arg_0__\n[K::LOG]\n"
    assert c["setup_program"].end_with?(want), c["setup_program"]
    assert_equal "$contract_recv__.f($contract_arg_0__)\n", c["call_program"]
    refute_includes c["setup_program"], "modifies"
  end

  def test_setup_and_call_run_under_cruby
    c = extract("main.rb" => TALLY)["contracts"][0]
    s0 = ContractExtract::SENTINELS[0].to_s
    b = TOPLEVEL_BINDING.dup
    Object.send(:remove_const, :K) if defined?(K)
    list = b.eval(c["setup_program"].gsub(s0, "5"))
    assert_equal [[]], list
    assert_equal 5, b.eval(c["call_program"].gsub(s0, "5"))
    assert_equal [[5]], list
  ensure
    Object.send(:remove_const, :K) if defined?(K)
  end

  GEOMETRY = <<~RUBY
    class Point
      extend T::Sig

      sig { params(x: Integer, y: Integer).void }
      def initialize(x, y)
        @x = x
        @y = y
      end

      def x = @x
    end

    class Segment
      extend T::Sig

      sig { params(from: Point, to: Point).void }
      def initialize(from, to)
        @from = from
        @to = to
      end

      def from = @from
    end

    module G
      extend T::Sig

      sig { params(s: Segment, name: String).returns(Point) }
      modifies { |s, _name| [s] }
      post { |s, name, r| r.equal?(s.from) && name.length >= 0 }
      def self.f(s, name) = s.from
    end
  RUBY

  def test_string_and_class_arguments
    c = extract("main.rb" => GEOMETRY)["contracts"][0]
    s0, s1, s2, s3 = ContractExtract::SENTINELS
    str = ContractExtract::STRING_SENTINELS[4]
    assert_equal %w[Segment String], c["types"]
    assert_equal([%w[s_from_x Int], %w[s_from_y Int], %w[s_to_x Int], %w[s_to_y Int], %w[name String]],
                 c["leaves"].map { |l| [l["name"], l["type"]] })
    assert_equal str, c["leaves"][4]["sentinel"]
    assert_equal ["Segment.new(Point.new(s_from_x, s_from_y), Point.new(s_to_x, s_to_y))", "name"], c["arguments"]
    built = "Segment.new(Point.new(#{s0}, #{s1}), Point.new(#{s2}, #{s3}))"
    assert_includes c["post_program"], "contract_arg_0__ = #{built}\ncontract_arg_1__ = \"#{str}\"\n"
    assert_includes c["post_program"], "s = contract_arg_0__\n"
    assert_includes c["post_program"], "(contract_result__.is_a?(Point)) && ("
    assert_includes c["setup_program"], "$contract_arg_0__ = #{built}\n"
    assert c["setup_program"].end_with?("s = $contract_arg_0__\n_name = $contract_arg_1__\n[s]\n")
  end

  def test_the_postcondition_sees_the_object_the_method_received
    c = extract("main.rb" => GEOMETRY)["contracts"][0]
    program = c["post_program"].gsub(ContractExtract::STRING_SENTINELS[4], "hi")
    ContractExtract::SENTINELS.first(4).each_with_index { |v, i| program = program.gsub(v.to_s, i.to_s) }
    assert_equal true, TOPLEVEL_BINDING.dup.eval(program)
  ensure
    %i[Point Segment G].each { |k| Object.send(:remove_const, k) if Object.const_defined?(k, false) }
  end

  def test_class_arguments_need_a_typed_initialize
    no_sig = "class P\n  def initialize(x); end\nend\n#{contract_in("pre { |p| true }\n  def self.f(p) = 1",
                                                                    sig: "sig { params(p: P).returns(Integer) }")}"
    assert_includes declined(no_sig), "P#initialize has no `sig`"
    loop_src = "class P\n  sig { params(q: P).void }\n  def initialize(q); end\nend\n" \
               "#{contract_in("pre { |p| true }\n  def self.f(p) = 1", sig: "sig { params(p: P).returns(Integer) }")}"
    assert_includes declined(loop_src), "P is built from itself"
    assert_includes declined(contract_in("pre { |x| true }\n  def self.f(x) = x",
                                         sig: "sig { params(x: Integer).returns(Nope) }")),
                    "the return type: Nope is not a class the program defines"
  end

  def test_modifies_defaults_to_nothing_and_self_is_the_receiver
    plain = extract("main.rb" => contract_in("pre { |x| true }\n  def self.f(x) = x"))["contracts"][0]
    assert_equal "[]", plain["modifies_source"]
    assert plain["setup_program"].end_with?("\n[]\n")
    src = contract_in("modifies { |x| [self, x] }\n  def f(x) = x")
    c = extract("main.rb" => src)["contracts"][0]
    assert_includes c["setup_program"], "$contract_recv__ = K.new\n"
    assert c["setup_program"].end_with?("[$contract_recv__, x]\n"), c["setup_program"]
    singleton = extract("main.rb" => contract_in("modifies { |x| [self] }\n  def self.f(x) = x"))["contracts"][0]
    assert_includes singleton["setup_program"], "$contract_recv__ = K\n" do |reason, src|
      assert_includes declined(src), reason, src
    end
  end

  def test_two_pre_blocks_are_refused
    e = assert_raises(ContractExtract::Unsupported) do
      extract("main.rb" => contract_in("pre { |x| true }\n  pre { |x| true }\n  def self.f(x) = x"))
    end
    assert_match(/two `pre` blocks/, e.message)
  end

  def test_instance_method_void_and_missing_blocks
    src = contract_in("post { |x, r| r.nil? }\n  def f(x); nil; end", sig: "sig { params(x: Integer).void }")
    c = extract("main.rb" => src)["contracts"][0]
    assert_equal "instance", c["kind"]
    assert_equal "true", c["pre_source"]
    assert_includes c["post_program"], "contract_result__ = K.new.f("
    assert_includes c["post_program"], "\n(r.nil?\n)\n"
  end

  def test_warnings_for_calls_that_may_have_effects
    c = extract("main.rb" => contract_in("post { |x, r| [x].push(r) }\n  def self.f(x) = x"))["contracts"][0]
    assert_equal ["post: calls `push`, which may have side effects"], c["warnings"]
  end

  ARRAYS = <<~RUBY
    module Lists
      sig { params(arr: T::Array[Integer], x: Integer).returns(T::Array[Integer]) }
      post { |a, x, r| r.equal?(a) && a.last == x }
      def self.add(arr, x)
        arr.push(x)
      end

      sig { params(n: Integer).returns(Integer) }
      post { |n, r| r == n }
      def self.id(n) = n
    end
  RUBY

  def test_array_arguments_are_stated_with_denm
    add, id = extract("main.rb" => ARRAYS)["contracts"]
    t = add["typed"]
    assert t["required"]
    assert_equal ["(.arrayOf .int)", ".int"], t["arguments"]
    assert_equal "(.arrayOf .int)", t["returns"]
    assert_equal %w[a x r], t["post_params"]
    assert_equal "a = nil\nx = nil\nr = nil\n(r.equal?(a) && a.last == x\n)\n", t["post_program"]
    assert_equal "__contract_a0 = nil\n__contract_a1 = nil\n(Lists.add(__contract_a0, __contract_a1)\n)\n",
                 t["call_program"]
    assert_equal "IntArray", add["leaves"][0]["type"]
    assert_equal %w[arr x], add["arguments"]
  end

  def test_integer_contracts_may_be_stated_with_denm
    id = extract("main.rb" => ARRAYS)["contracts"][1]
    t = id["typed"]
    refute t["required"]
    assert_equal [".int"], t["arguments"]
    assert_equal ".int", t["returns"]
    assert_equal "__contract_a0 = nil\n(Lists.id(__contract_a0)\n)\n", t["call_program"]
    {
      "an instance method" => contract_in("post { |n, r| true }\n  def f(n) = n",
                                          sig: "sig { params(n: Integer).returns(Integer) }"),
      "a String argument" => contract_in("post { |s, r| true }\n  def self.f(s) = 1",
                                         sig: "sig { params(s: String).returns(Integer) }"),
      "a modifies block" => contract_in("modifies { |n| [] }\n  def self.f(n) = n",
                                        sig: "sig { params(n: Integer).returns(Integer) }")
    }.each do |what, src|
      assert_nil extract("main.rb" => src)["contracts"][0]["typed"], what
    end
  end

  POINTS = <<~RUBY
    class Point
      extend T::Sig
      sig { params(x: Integer, y: Integer).void }
      def initialize(x, y)
        @x = x
        @y = y
      end

      def x = @x

      def move(dx)
        @x += dx
        instance_variable_set(:@y, 0)
      end
    end
    module Plane
      extend T::Sig
      extend Contracts
      sig { params(p: Point, n: Integer).returns(Integer) }
      post { |p, n, r| true }
      def self.f(p, n) = n
    end
  RUBY

  def test_object_arguments_may_be_stated_with_denm
    r = extract("main.rb" => POINTS)
    t = r["contracts"][0]["typed"]
    refute t["required"]
    # An object's type is the type checker's to give (prover/types.py).
    assert_equal [nil, ".int"], t["arguments"]
    assert_equal [{ "index" => 0, "param" => "p", "class" => "Point" }], t["objects"]
  end

  def test_the_definitions_with_their_sigs_and_the_fields_written_after_initialize
    r = extract("main.rb" => POINTS)
    assert_includes r["signed_definitions"], "sig { params(x: Integer, y: Integer).void }"
    refute_includes r["definitions"], "sig {"
    refute_includes r["signed_definitions"], "post {"
    # Only the sigs differ: the same definitions, in the same order.
    assert_equal r["definitions"].lines.length, r["signed_definitions"].lines.length
    assert_equal [%w[move 12], %w[move 13]], r["ivar_writes"].map { |w| [w["method"], w["line"].to_s] }
  end

  def test_an_array_test_runs_under_cruby
    c = extract("main.rb" => ARRAYS)["contracts"][0]
    s0, s1 = ContractExtract::SENTINELS
    program = c["post_program"].gsub(s0.to_s, "3, 1").gsub(s1.to_s, "4")
    assert_equal true, TOPLEVEL_BINDING.eval(program)
  ensure
    Object.send(:remove_const, :Lists) if defined?(Lists)
  end

  def test_array_declines
    {
      "every argument must be an Integer" =>
        contract_in("pre { |a, s| true }\n  def self.f(a, s) = a",
                    sig: "sig { params(a: T::Array[Integer], s: String).returns(Integer) }"),
      "needs a `def self.` method" =>
        contract_in("pre { |a| true }\n  def f(a) = a", sig: "sig { params(a: T::Array[Integer]).returns(Integer) }"),
      "`modifies` with an Array argument" =>
        contract_in("modifies { |a| [a] }\n  def self.f(a) = a",
                    sig: "sig { params(a: T::Array[Integer]).returns(Integer) }"),
      "argument `a` has type T::Array[String]" =>
        contract_in("pre { |a| true }\n  def self.f(a) = a",
                    sig: "sig { params(a: T::Array[String]).returns(Integer) }")
    }.each do |reason, src|
      assert_includes declined(src), reason, src
    end
  end

  def read_type(text, classes = [])
    ContractExtract::SigTypes.read(text, "here") { |n| classes.include?(n) ? n : nil }
  end

  def test_sig_types_are_read_by_to_ty
    union = read_type("T.any(String, T::Array[Integer])")
    assert_equal "(.union (.cls \"String\") (.arrayOf .int))", ContractExtract::SigTypes.lean(union)
    assert ContractExtract::SigTypes.array?(union)
    assert_equal({ "tag" => "cls", "name" => "Geo::Point" }, read_type("::Geo::Point", ["Geo::Point"]))
    assert_equal "(.nilable (.cls \"Geo::Point\"))",
                 ContractExtract::SigTypes.lean(read_type("T.nilable(Geo::Point)", ["Geo::Point"]))
    assert_equal ".float", ContractExtract::SigTypes.lean(read_type("Float"))
    assert_nil ContractExtract::SigTypes.ruby_check(read_type("void"), "r")
    e = assert_raises(ContractExtract::Unsupported) { read_type("T.any(A, B, C)") }
    assert_match(/T.any of two types/, e.message)
  end

  def test_type_checks_run_under_cruby
    {
      "T.any(String, T::Array[Integer])" => [["a", [1, 2], []], [1, [1, "a"], nil]],
      "T.nilable(T::Array[T::Array[Integer]])" => [[nil, [[1], []]], [[1], [[nil]]]],
      "T::Hash[Symbol, Integer]" => [[{}, { a: 1 }], [{ "a" => 1 }, { a: nil }, []]],
      "T::Boolean" => [[true, false], [nil, 0]],
      "Float" => [[1.5], [1]]
    }.each do |type, (good, bad)|
      check = ContractExtract::SigTypes.ruby_check(read_type(type), "r")
      good.each { |v| assert_equal true, eval_check(check, v), "#{type} #{v.inspect}" }
      bad.each { |v| assert_equal false, eval_check(check, v), "#{type} #{v.inspect}" }
    end
  end

  def eval_check(check, value)
    b = binding
    b.local_variable_set(:r, value)
    b.eval(check)
  end

  def test_a_union_result_with_an_array_is_stated_with_denm
    c = extract("main.rb" => contract_in("post { |n, r| true }\n  def self.f(n) = n > 0 ? \"pos\" : [n]",
                                         sig: "sig { params(n: Integer).returns(T.any(String, T::Array[Integer])) }"))
    t = c["contracts"][0]["typed"]
    assert_equal [".int"], t["arguments"]
    assert_equal "(.union (.cls \"String\") (.arrayOf .int))", t["returns"]
  end

  def test_nested_owner
    src = "module A\n#{contract_in("pre { |x| true }\n  def self.f(x) = x")}end\n"
    assert_equal "A::K", extract("main.rb" => src)["contracts"][0]["owner"]
  end
end

class TestRuntime < Minitest::Test
  def setup
    require "sorbet-runtime"
    require RUNTIME
  end

  def klass
    Class.new do
      extend Contracts

      pre { |n| n >= 0 }
      post { |n, r| r == n * 2 }
      def double(n) = n + n

      post { |_n, r| r.positive? }
      def self.bad(n) = n

      def loop_check(n)
        invariant { n < 3 }
      end

      modifies { |_n| [] }
      def self.framed(n) = n

      modifies { |_n| [] }
      post { |_n, r| r.positive? }
      def self.framed_bad(n) = n
    end
  end

  def test_contracts_are_checked_at_run_time
    k = klass
    assert_equal 4, k.new.double(2)
    assert_raises(Contracts::PreconditionFailed) { k.new.double(-1) }
    assert_equal 1, k.bad(1)
    assert_raises(Contracts::PostconditionFailed) { k.bad(-1) }
    assert_nil k.new.loop_check(1)
    assert_raises(Contracts::InvariantFailed) { k.new.loop_check(5) }
    assert_equal(-1, k.framed(-1))
    assert_raises(Contracts::PostconditionFailed) { k.framed_bad(-1) }
  end
end
