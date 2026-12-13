"""Unit tests for the prover. None of them calls the Anthropic API or Lean.

python3 -m pytest books/Books/Contracts/prover/tests
"""

from __future__ import annotations

import json
import os
import subprocess
from types import SimpleNamespace as NS
from unittest import mock

import pytest
from prover import agent, cli, falsify, lean, pipeline

S = [7000000000000000000000000001 + i * 1000000 for i in range(16)]
AUDIT = (
    "'Books.Contracts.Proved.ArithSumTo.contract_holds' depends on axioms: [propext, Quot.sound]"
)


def contract(**kw) -> dict:
    c = {
        "owner": "Arith", "method": "sum_to", "kind": "singleton", "file": "/x/sum.rb", "line": 3,
        "params": ["n"], "types": ["Integer"], "returns": "Integer",
        "pre_source": "n >= 0", "post_source": "2 * t == n * (n + 1)", "invariants": [],
        "pre_program": f"n = {S[0]}\n(n >= 0\n)\n",
        "post_program": f"r = Arith.sum_to({S[0]})\nn = {S[0]}\n(r)\n", "warnings": [],
        "modifies_source": "[]", "setup_program": f"$contract_recv__ = Arith\nn = {S[0]}\n[]\n",
        "call_program": f"$contract_recv__.sum_to({S[0]})\n",
    }  # fmt: skip
    c.update(kw)
    return c


def term(n: int) -> str:
    return f"RubyCore.Expr.seq [RubyCore.Expr.int {n}, RubyCore.Expr.int 3]"


@pytest.fixture
def h() -> lean.Header:
    return lean.Header("ArithSumTo", ["n"], S[:1], "HEADER", contract())


# ── names and text ───────────────────────────────────────────────────────────


@pytest.mark.parametrize(
    ("ruby", "lean_name"), [("x", "x"), ("_x", "x"), ("fun", "a_fun"), ("_", "arg"), ("x?", "x_")]
)
def test_lean_ident(ruby, lean_name):
    assert lean.lean_ident(ruby) == lean_name


def test_names():
    assert lean.camel("Arith::sum_to?") == "ArithSumTo"
    assert lean.contract_name(contract()) == "ArithSumTo"
    assert lean.module_name("X") == "Books.Contracts.Proved.X"
    assert lean.lean_string('a"b\\c\n\t\x01') == '"a\\"b\\\\c\\n\\t\\x01"'
    assert lean.ruby_comment("a\n\n  \nb -/") == "a\nb - /"


def test_projections():
    assert lean._projections(1) == ["a"]
    assert lean._projections(3) == ["a.1", "a.2.1", "a.2.2"]
    assert lean._tuple_type(0) == "Unit"
    assert lean._tuple_type(2) == "Int × Int"
    assert lean._apply_proj("pre", 0) == "pre"
    assert lean._projs(2) == " a.1 a.2"


def test_abstract():
    assert lean.abstract(term(S[0]), [S[0]], ["n"]) == term(0).replace("int 0", "int n")
    with pytest.raises(lean.ContractError, match="does not occur"):
        lean.abstract(term(5), [S[0]], ["n"])
    with pytest.raises(lean.ContractError, match="survived"):
        lean.abstract(f'{term(S[0])} RubyCore.Expr.int {S[1]} "{S[1]}"', S[:2], ["n", "m"])


# ── the statement ────────────────────────────────────────────────────────────


LITERAL = "{ (start defs) with\n  ctl := RubyCore.Ctl.value RubyCore.Value.nil }"


def header(c, term_text=None, literal=LITERAL, typed=False):
    with (
        mock.patch.object(lean, "lean_term", return_value=term_text or term(S[0])),
        mock.patch.object(lean, "export_json", return_value='{"v":1}'),
        mock.patch.object(lean, "machine_literal", return_value=literal),
        mock.patch.object(lean.world, "generate", return_value="WORLD SECTION\n"),
    ):
        return lean.header(c, S, typed)


def test_header():
    hd = header(contract())
    assert hd.name == "ArithSumTo"
    assert hd.binder == "(n : Int)"
    assert hd.apply("post") == "post n"
    statement = "∀ (n : Int), Accepts (pre n) → Accepts (post n) ∧ Modifies (setup n) (call)"
    assert f"def Statement : Prop :=\n  {statement}" in hd.text
    for kind in ("pre", "post", "setup"):
        assert f'#guard exports "{{\\"v\\":1}}" ({kind} ({S[0]}))' in hd.text
        assert f"(fun (a : Int) => {kind} a)" in hd.text
    assert '#guard exports "{\\"v\\":1}" (call)' in hd.text
    assert "(fun (_ : Int) => call)" in hd.text
    assert "def call : Expr :=" in hd.text
    assert "fun a => h a" in hd.text
    assert "modifies { [] }" in hd.text


def test_header_without_arguments():
    c = contract(
        params=[], types=[], pre_program="(true)\n", post_program="(true)\n",
        setup_program="[]\n", call_program="$contract_recv__.f()\n",
    )  # fmt: skip
    hd = header(c, "RubyCore.Expr.nil")
    assert (
        "def Statement : Prop :=\n  Accepts (pre) → Accepts (post) ∧ Modifies (setup) (call)"
        in hd.text
    )
    assert "returns(Integer)" in hd.text
    assert hd.binder == ""


STR = "contract-arg-2-q7v3"


def typed_contract():
    leaves = [
        {"name": "p_x", "type": "Int", "sentinel": str(S[0])},
        {"name": "p_y", "type": "Int", "sentinel": str(S[1])},
        {"name": "s", "type": "String", "sentinel": STR},
    ]
    return contract(
        params=["p", "s"], types=["Point", "String"], leaves=leaves,
        arguments=["Point.new(p_x, p_y)", "s"],
    )  # fmt: skip


def test_header_with_string_and_class_arguments():
    term = f'RubyCore.Expr.int {S[0]} RubyCore.Expr.int {S[1]} RubyCore.Expr.str "{STR}"'
    hd = header(typed_contract(), term)
    assert hd.binder == "(p_x p_y : Int) (s : String)"
    assert hd.types == ["Int", "Int", "String"]
    assert "def pre (p_x p_y : Int) (s : String) : Expr :=" in hd.text
    assert f'(pre ({S[0]}) ({S[1]}) "{STR}")' in hd.text
    assert "* `p` is `Point.new(p_x, p_y)`" in hd.text
    assert "sig { params(p: Point, s: String).returns(Integer) }" in hd.text
    assert "(fun (a : Int × Int × String) => pre a.1 a.2.1 a.2.2)" in hd.text


def array_contract():
    leaves = [
        {"name": "arr", "type": "IntArray", "sentinel": str(S[0])},
        {"name": "rest", "type": "Int", "sentinel": str(S[1])},
    ]
    typed = {
        "arguments": ["(.arrayOf .int)", ".int"],
        "returns": "(.arrayOf .int)",
        "definitions": "module Lists\nend\n",
        "pre_params": ["arr", "rest"],
        "pre_program": "arr = nil\nrest = nil\n(true\n)\n",
        "post_params": ["a", "x", "r"],
        "post_program": "a = nil\nx = nil\nr = nil\n(r.equal?(a)\n)\n",
        "call_program": "__contract_a0 = nil\n__contract_a1 = nil\n(Lists.add(__contract_a0, __contract_a1)\n)\n",
    }
    return contract(
        owner="Lists", method="add", params=["arr", "rest"],
        types=["T::Array[Integer]", "Integer"], returns="T::Array[Integer]",
        leaves=leaves, arguments=["arr", "rest"], typed=typed,
    )  # fmt: skip


def test_typed_header():
    hd = header(array_contract(), "RubyCore.Expr.nil")
    assert hd.typed
    assert hd.name == "ListsAdd"
    # `rest` names the objects after the arguments, so the argument is renamed.
    assert hd.params == ["arr", "rest_arg"]
    assert "import Books.Contracts.Denotation" in hd.text
    # One statement, for any family of placements of the object arguments, and the
    # two families: the first free ids, and every placement.
    assert (
        "abbrev argObjects (arr : Array Value) : List RubyCore.Object :=\n  [arrayObj arr]"
        in hd.text
    )
    assert (
        "def StatementIn (F : Machine → List RubyCore.Object → Type) [Placements F] : Prop :=\n"
        "  ∀ (arr : Array Value) (rest_arg : Value) (P : F m₀ (argObjects arr)),\n"
        "    HoldsAt (Placements.machine P) [Placements.arg P 0, rest_arg] [(.arrayOf .int), .int] "
        "(.arrayOf .int) call\n"
        '      ["arr", "rest"] pre ["a", "x", "r"] post'
    ) in hd.text
    assert "abbrev Statement : Prop := StatementIn FirstFree" in hd.text
    assert "abbrev StrongStatement : Prop := StatementIn Placement" in hd.text
    assert "  fun arr rest_arg P => h arr rest_arg (Placements.place P)" in hd.text
    # The concrete statement, as a proof by running states it.
    assert (
        "    (h : ∀ (arr : Array Value) (rest_arg : Value) (rest : List RubyCore.Object),\n"
        "      HoldsAt (world m₀ (argObjects arr) rest) [slot m₀ 0, rest_arg] [(.arrayOf .int), .int] "
        "(.arrayOf .int) call\n"
        '        ["arr", "rest"] pre ["a", "x", "r"] post) :\n'
        "    Statement :=\n"
        "  fun arr rest_arg P => h arr rest_arg P.rest"
    ) in hd.text
    assert "def post : Expr := body 3 postProgram" in hd.text
    assert "def call : Expr := body 2 callProgram" in hd.text
    assert "#guard finishes 100000 defs" in hd.text
    for k in ("defs", "preProgram", "postProgram", "callProgram"):
        assert f'#guard exports "{{\\"v\\":1}}" {k}' in hd.text
    # The world's machine is written out, and proved to be the definitions' machine.
    assert "def m₀ : Machine :=\n  { (start defs) with\n    ctl := RubyCore.Ctl.value" in hd.text
    assert "theorem m₀_finished : m₀ = finished 100000 defs := by kernel_rfl" in hd.text
    # The world's facts follow the statement.
    assert hd.text.endswith("P.rest\n\nWORLD SECTION\n")
    # The program logic is imported and opened, to prove the statement with.
    assert "import Books.ProgramLogic.ContractProofs" in hd.text
    assert "open Books.ProgramLogic\n" in lean.preamble(hd)
    assert "open Books.Contracts.MachineTerm (classPayload)" in lean.preamble(hd)
    assert lean.preamble(hd).startswith("namespace Books.Contracts.Proved.ListsAdd\n")
    assert lean.preamble(hd).endswith("set_option maxHeartbeats 0")


def test_integer_contracts_are_typed_when_asked():
    c = array_contract()
    with (
        mock.patch.object(lean, "typed_header", return_value="typed"),
        mock.patch.object(lean, "leaves_of", side_effect=lean.ContractError("untyped")),
    ):
        c["typed"]["required"] = False
        with pytest.raises(lean.ContractError, match="untyped"):
            lean.header(c, S)
        assert lean.header(c, S, typed=True) == "typed"
        # One the extractor can only state the typed way is stated so either way.
        c["typed"]["required"] = True
        assert lean.header(c, S) == "typed"
        del c["typed"]["required"]
        assert lean.header(c, S) == "typed"


SPINE = 'Checker.Ty.ivarCons "@x" (Checker.Ty.int) (Checker.Ty.ivarCons "@y" (Checker.Ty.int) (Checker.Ty.ivar0))'


def object_contract():
    """`Plane.dot(p, n)`: a Point, as types.annotate leaves it, and an Integer."""
    fields = [["@x", "Checker.Ty.int"], ["@y", "Checker.Ty.int"]]
    typed = {
        "required": False,
        "arguments": [f'(.inst "Point" ({SPINE}))', ".int"],
        "objects": [{"index": 0, "param": "p", "class": "Point", "fields": fields,
                     "leaves": ["p_x", "p_y"]}],
        "returns": ".int",
        "definitions": "class Point\nend\n",
        "pre_params": ["p", "n"],
        "pre_program": "p = nil\nn = nil\n(true\n)\n",
        "post_params": ["p", "n", "r"],
        "post_program": "p = nil\nn = nil\nr = nil\n(true\n)\n",
        "call_program": "__contract_a0 = nil\n__contract_a1 = nil\n(Plane.dot(__contract_a0, __contract_a1)\n)\n",
    }  # fmt: skip
    leaves = [
        {"name": "p_x", "type": "Int", "sentinel": str(S[0])},
        {"name": "p_y", "type": "Int", "sentinel": str(S[1])},
        {"name": "n", "type": "Int", "sentinel": str(S[2])},
    ]
    return contract(
        owner="Plane", method="dot", params=["p", "n"], types=["Point", "Integer"],
        returns="Integer", leaves=leaves, arguments=["Point.new(p_x, p_y)", "n"], typed=typed,
    )  # fmt: skip


def test_typed_header_with_an_object_argument():
    hd = header(object_contract(), "RubyCore.Expr.nil", typed=True)
    assert hd.params == ["p_x", "p_y", "n"]
    placed = 'instObj (classIdOf m₀ "Point") [("@y", p_y), ("@x", p_x)]'
    assert f"abbrev argObjects (p_x p_y : Value) : List RubyCore.Object :=\n  [{placed}]" in hd.text
    assert (
        "  ∀ (p_x p_y n : Value) (P : F m₀ (argObjects p_x p_y)),\n"
        "    HoldsAt (Placements.machine P) [Placements.arg P 0, n] "
        f'[(.inst "Point" ({SPINE})), .int] .int call'
    ) in hd.text
    # The call binds one local per parameter, not per field.
    assert "def call : Expr := body 2 callProgram" in hd.text
    assert (
        "* `p`: an ordinary `Point` whose instance variables are `@x`: Integer, `@y`: Integer"
        in hd.text
    )
    objs = lean.world_objects(object_contract())
    assert objs == [lean.world.Obj(0, "Point", [("@x", "p_x"), ("@y", "p_y")])]


def test_a_typed_statement_the_checker_could_not_give_is_declined():
    c = object_contract()
    c["typed"]["error"] = "the type checker does not accept the program (REJECTED)"
    with pytest.raises(lean.ContractError, match="does not accept"):
        header(c, "RubyCore.Expr.nil", typed=True)


def test_typed_header_without_a_literal():
    hd = header(array_contract(), "RubyCore.Expr.nil", literal=None)
    assert "def m₀ : Machine := finished 100000 defs" in hd.text
    assert "m₀_finished" not in hd.text


def test_the_world_section_is_generated_from_the_programs():
    c = array_contract()
    with (
        mock.patch.object(lean, "lean_term", side_effect=lambda p: f"TERM[{p.strip()[:8]}]"),
        mock.patch.object(lean, "export_json", return_value='{"v":1}'),
        mock.patch.object(lean, "machine_literal", return_value=None),
        mock.patch.object(lean.world, "generate", return_value="") as gen,
    ):
        hd = lean.header(c, S)
    contract, text, end, m0_def, defs, texts, _run, objs = gen.call_args[0]
    assert objs == []
    assert contract is c
    assert text == hd.text
    assert end == "end Books.Contracts.Proved.ListsAdd\n"
    assert m0_def == "def m₀ : Machine := finished 100000 defs"
    # The definitions are the whole program; only the contract's programs say
    # which builtins are called.
    assert defs == "TERM[module L]"
    assert defs not in texts
    assert len(texts) == 3


def test_machine_literal():
    with mock.patch.object(lean, "lean", return_value=(0, LITERAL + "\n")) as run:
        assert lean.machine_literal("RubyCore.Expr.nil") == LITERAL
    code = run.call_args[0][0]
    assert "def defs : Expr :=\n  RubyCore.Expr.nil" in code
    assert '#eval IO.println (Books.Contracts.MachineTerm.machineTerm "(start defs)"' in code
    for ret in [
        (1, LITERAL),
        (0, "Proof.lean:1:0: error: no"),
        (0, LITERAL + "\nx.lean:2:0: error: y"),
    ]:
        with mock.patch.object(lean, "lean", return_value=ret):
            assert lean.machine_literal("RubyCore.Expr.nil") is None


def test_typed_surveys():
    hd = header(array_contract(), "RubyCore.Expr.nil")
    pre, call, post = pipeline.typed_surveys(hd)
    world = "world m₀ [arrayObj (#[.int 1, .int 2])] []"
    assert (
        pre == f'#kernel_steps 20000 (bindIn ({world}) ["arr", "rest"] [slot m₀ 0, .int 1] pre)\n'
    )
    assert call == f"#kernel_steps 20000 (bindIn ({world}) (argNames 2) [slot m₀ 0, .int 1] call)\n"
    assert '["a", "x", "r"] ([slot m₀ 0, .int 1] ++ [(outcome' in post


def test_typed_surveys_with_an_object_argument():
    hd = header(object_contract(), "RubyCore.Expr.nil", typed=True)
    pre, _, _ = pipeline.typed_surveys(hd)
    world = 'world m₀ [instObj (classIdOf m₀ "Point") [("@y", .int 1), ("@x", .int 1)]] []'
    assert pre == f'#kernel_steps 20000 (bindIn ({world}) ["p", "n"] [slot m₀ 0, .int 1] pre)\n'


def test_array_inputs():
    cases = falsify.inputs(["IntArray", "Int"], 12)
    assert cases[0] == ([], 0)
    assert all(isinstance(a, list) for a, _ in cases)
    program = f"a = [{S[0]}]\nx = {S[1]}\n"
    assert (
        falsify.instantiate(program, [str(S[0]), str(S[1])], ([3, -1], 2)) == "a = [3, -1]\nx = 2\n"
    )
    assert falsify.instantiate(program, [str(S[0]), str(S[1])], ([], 2)) == "a = []\nx = 2\n"


def test_binders_and_string_abstraction():
    assert lean.binders(["a", "b", "s", "c"], ["Int", "Int", "String", "Int"]) == (
        "(a b : Int) (s : String) (c : Int)"
    )
    term = f'RubyCore.Expr.str "{STR}" RubyCore.Expr.str "other"'
    assert (
        lean.abstract(term, [STR], ["s"], ["String"])
        == 'RubyCore.Expr.str s RubyCore.Expr.str "other"'
    )
    with pytest.raises(lean.ContractError, match="survived"):
        lean.abstract(f'RubyCore.Expr.str "{STR}" "{STR}x"', [STR], ["s"], ["String"])
    assert lean.abstract("RubyCore.Expr.nil", [STR], ["s"], ["String"], required=False) == (
        "RubyCore.Expr.nil"
    )


def test_header_with_clashing_names():
    with pytest.raises(lean.ContractError, match="same Lean name"):
        header(contract(params=["x", "_x"], types=["Int", "Int"]))


def test_lean_term_and_export():
    ok = NS(returncode=0, stdout="TERM\n", stderr="")
    bad = NS(returncode=3, stdout="", stderr="no")
    with mock.patch.object(lean, "run", return_value=ok):
        assert lean.lean_term("1") == "TERM"
        assert lean.export_json("1") == "TERM\n"
    with mock.patch.object(lean, "run", return_value=bad):
        with pytest.raises(lean.ContractError, match="cannot state"):
            lean.lean_term("1")
        with pytest.raises(lean.ContractError, match="declines"):
            lean.export_json("1")


# ── the check ────────────────────────────────────────────────────────────────


def test_forbidden_text(h):
    assert lean.forbidden("theorem proof : Statement := by sorry") == ["sorry"]
    assert lean.forbidden("-- admits\nnative_decide") == ["native_decide"]
    assert lean.forbidden("Classical.choice") == []
    o = lean.check(h, "axiom x : False")
    assert not o.ok
    assert "axiom" in o.messages


def test_check_accepts(h):
    with mock.patch.object(lean, "lean", return_value=(0, AUDIT)) as run:
        o = lean.check(h, "theorem proof : Statement := x")
    assert o.ok
    assert o.audit == AUDIT
    text = run.call_args[0][0]
    assert text.startswith("HEADER\n/-! ## The proof -/")
    assert "theorem _root_.Books.Contracts.Proved.ArithSumTo.contract_holds" in text


@pytest.mark.parametrize(
    ("ret", "why"),
    [
        ((1, "Proof.lean:3:4: error: nope"), "error"),
        ((0, "Proof.lean:3:4: error: nope"), "error"),
        ((0, "declaration uses 'sorry'\n" + AUDIT), "sorry"),
        ((0, ""), "did not run"),
        ((0, AUDIT.replace("Quot.sound", "Foo.bar")), "non-standard"),
    ],
)
def test_check_rejects(h, ret, why):
    with mock.patch.object(lean, "lean", return_value=ret):
        o = lean.check(h, "theorem proof : Statement := x")
    assert not o.ok
    assert why in o.messages


def test_a_typed_check_records_what_the_proof_used_of_the_logic(h):
    th = lean.Header("ArithSumTo", ["n"], S[:1], "HEADER", contract(), typed=True)
    assert "#logic_uses _root_.Books.Contracts.Proved.ArithSumTo.contract_holds" in lean.footer(th)
    assert "#logic_uses" not in lean.footer(h)
    assert "#logic_uses" not in lean.final_file(th, "theorem proof : Statement := x", AUDIT)
    out = AUDIT + "\nprogram logic uses: [Books.ProgramLogic.back_seq_one, Books.ProgramLogic.A.b]"
    with mock.patch.object(lean, "lean", return_value=(0, out)):
        assert lean.check(th, "theorem proof : Statement := x").uses == ["back_seq_one", "A.b"]
    with mock.patch.object(lean, "lean", return_value=(0, AUDIT + "\nprogram logic uses: []")):
        assert lean.check(th, "theorem proof : Statement := x").uses == []
    with mock.patch.object(lean, "lean", return_value=(0, AUDIT)):
        assert lean.check(h, "theorem proof : Statement := x").uses is None


def test_check_without_axioms(h):
    line = "'Books.Contracts.Proved.ArithSumTo.contract_holds' does not depend on any axioms"
    with mock.patch.object(lean, "lean", return_value=(0, line)):
        assert lean.check(h, "theorem proof : Statement := x").ok


def test_final_file(h):
    text = lean.final_file(h, "theorem proof : Statement := x\n\n", AUDIT)
    assert f"/-- info: {AUDIT} -/\n#guard_msgs in\n#print axioms" in text
    assert cli.saved_proof_text(text) == "theorem proof : Statement := x\n"
    assert cli.saved_proof_text("no markers") is None


def test_explore(h):
    assert "refused" in lean.explore(h, "axiom x : False")
    with mock.patch.object(lean, "lean", return_value=(0, "")) as run:
        assert "no messages" in lean.explore(h, "#check 1")
    assert "end Books.Contracts.Proved.ArithSumTo" in run.call_args[0][0]


class FakePopen:
    """A Lean process that finishes after `ticks` half-second waits (never, if None)."""

    def __init__(self, ticks, out="x", returncode=0):
        self.ticks, self.out, self.returncode, self.killed = ticks, out, returncode, False
        self.cmd = None

    def __call__(self, cmd, **kw):
        self.cmd = cmd
        return self

    def communicate(self, timeout=None):
        if self.killed or (self.ticks is not None and self.ticks <= 0):
            return self.out, None
        if self.ticks is not None:
            self.ticks -= 1
        raise subprocess.TimeoutExpired("lean", timeout)

    def kill(self):
        self.killed = True


def test_lean_runs_in_the_books_package():
    fake = FakePopen(1)
    with mock.patch.object(lean.subprocess, "Popen", fake):
        assert lean.lean("text") == (0, "x")
    assert fake.cmd[:3] == ["/bin/sh", "-c", 'ulimit -t "$0" && exec "$@"']
    assert fake.cmd[3] == "960"
    assert fake.cmd[4:7] == ["lake", "env", "lean"]
    assert not os.path.exists(fake.cmd[7])
    slow = FakePopen(None)
    with mock.patch.object(lean.subprocess, "Popen", slow):
        assert lean.lean("text", timeout=1)[0] == 124
    assert slow.killed


def test_lean_runs_stop_when_cancelled():
    import threading

    event = threading.Event()
    event.set()
    with lean.cancellation(event), pytest.raises(lean.Cancelled):
        lean.lean("text")
    stuck = FakePopen(None)
    event = threading.Event()

    def communicate(timeout=None, real=stuck.communicate):
        event.set()
        return real(timeout)

    stuck.communicate = communicate
    with (
        mock.patch.object(lean.subprocess, "Popen", stuck),
        lean.cancellation(event),
        pytest.raises(lean.Cancelled),
    ):
        lean.lean("text")
    assert stuck.killed
    assert not lean.cancelled()


@pytest.mark.parametrize(
    "text",
    [
        "#eval Books.trace 3 m",
        "run_tac do pure ()",
        "open Lean in theorem t : True := trivial",
        "def f : IO Unit := pure ()",
        "theorem t : True := by_elab pure ()",
        "initialize foo : Nat ← pure 1",
        "simproc s (x) := fun _ => pure .continue",
        "_root_.Lean.Meta.foo",
    ],
)
def test_code_execution_is_refused(text):
    assert lean.forbidden(text)


def test_ordinary_proofs_are_not_refused():
    text = "theorem proof : Statement := fun a _ => ⟨post_ok a, frame a⟩ -- Leanness, IOU"
    assert lean.forbidden(text) == []


# ── testing before proving ───────────────────────────────────────────────────


def test_inputs():
    assert falsify.inputs(0, 10) == [()]
    assert len(falsify.inputs(1, 100)) == len(falsify.POOL)
    two = falsify.inputs(2, 20)
    assert len(two) == 20
    assert two[:9] == [(a, b) for a in (0, 1, -1) for b in (0, 1, -1)]
    assert two == falsify.inputs(2, 20)
    assert falsify.instantiate(f"{S[0]} + {S[1]}", S, (4, -2)) == "4 + -2"


def test_inputs_cost_follows_the_limit():
    # 14 ** 8 combinations: the sample must not list them.
    eight = falsify.inputs(8, 40)
    assert len(eight) == len(set(eight)) == 40
    assert eight[0] == (0,) * 8
    assert eight == falsify.inputs(8, 40)


def test_string_inputs():
    cases = falsify.inputs(["String", "Int"], 6)
    assert cases[0] == ("", 0)
    assert all(isinstance(a, str) and isinstance(b, int) for a, b in cases)
    assert falsify.ruby_literal('q"#{x}') == '"q\\"\\#{x}"'
    program = f'x = "{STR}"\ny = {S[0]}\n'
    assert falsify.instantiate(program, [STR, str(S[0])], ("a b", 5)) == 'x = "a b"\ny = 5\n'
    with (
        mock.patch.object(falsify, "cruby", return_value="T"),
        mock.patch.object(falsify, "model", return_value="T"),
    ):
        r = falsify.falsify(typed_contract(), limit=4, jobs=1)
    assert (r.tried, r.accepted) == (4, 4)


def run_with(cruby_engine, model_engine, cruby=False):
    with (
        mock.patch.object(falsify, "cruby", side_effect=cruby_engine),
        mock.patch.object(falsify, "model", side_effect=model_engine),
    ):
        return falsify.falsify(contract(), S, limit=5, jobs=1, cruby=cruby)


def accepts_pre(program):
    return "T" if "(n >= 0" in program else "F"


def test_counterexample():
    r = run_with(accepts_pre, accepts_pre)
    assert (r.tried, r.accepted, len(r.counterexamples)) == (5, 5, 5)
    assert "counterexample: arguments [0]" in r.summary()


def test_the_model_alone_decides_counterexamples():
    def never(_program):
        raise AssertionError("CRuby ran")

    r = run_with(never, lambda p: "T" if "(n >= 0" in p else "E:ZeroDivisionError")
    assert (r.accepted, len(r.counterexamples), r.disagreements) == (5, 5, [])
    assert r.to_json()["engines"] == ["model"]
    assert "on the model," in r.summary()
    unsupported = run_with(never, lambda p: "T" if "(n >= 0" in p else "U:no Foo")
    assert (unsupported.accepted, unsupported.counterexamples) == (5, [])


def test_disagreement_and_unsupported():
    r = run_with(lambda p: "T", lambda p: "F" if "(n >= 0" in p else "U:no Foo", cruby=True)
    assert len(r.disagreements) == 5
    assert r.unsupported == ["no Foo"] * 5
    assert "disagree" in r.summary()
    assert "does not support: no Foo" in r.summary()


def test_timeouts_and_shared_exceptions_are_not_findings():
    r = run_with(lambda p: "T" if "(n >= 0" in p else "?:timeout", lambda p: "?:timeout")
    assert (r.accepted, r.counterexamples, r.disagreements) == (0, [], [])
    r = run_with(lambda p: "E:ZeroDivisionError", lambda p: "E:ZeroDivisionError")
    assert (r.accepted, r.disagreements) == (0, [])


@pytest.mark.parametrize(
    ("out", "want"),
    [
        ('{"result_repr": "nil", "exception": null}', "F"),
        ('{"result_repr": "3", "exception": null}', "T"),
        ('{"result_repr": "3", "exception": "ZeroDivisionError: divided"}', "E:ZeroDivisionError"),
        ('{"timed_out": true}', "E:timeout"),
        ("garbage", "E:status 0"),
    ],
)
def test_model_outcomes(out, want):
    with mock.patch.object(falsify, "run", return_value=NS(returncode=0, stdout=out, stderr="")):
        assert falsify.model("x") == want


def test_engine_edges():
    with mock.patch.object(
        falsify, "run", return_value=NS(returncode=3, stdout="", stderr="a\nno x")
    ):
        assert falsify.model("x") == "U:no x"
    with mock.patch.object(falsify, "run", return_value=NS(returncode=0, stdout="F", stderr="")):
        assert falsify.cruby("x") == "F"
    with mock.patch.object(falsify, "run", side_effect=subprocess.TimeoutExpired("x", 1)):
        assert falsify.cruby("x") == "?:timeout"
        assert falsify.model("x") == "?:timeout"


# ── the agent loop ───────────────────────────────────────────────────────────


def block(kind, **kw):
    return NS(type=kind, **kw)


def message(*content, stop="tool_use"):
    usage = NS(input_tokens=10, output_tokens=5, cache_read_input_tokens=0)
    return NS(content=list(content), stop_reason=stop, usage=usage)


class FakeClient:
    """Answers each request with the next scripted message, and keeps the requests."""

    def __init__(self, script):
        self.script = list(script)
        self.requests = []
        self.beta = NS(messages=NS(stream=self.stream))

    def stream(self, **kw):
        self.requests.append({**kw, "messages": list(kw["messages"])})
        item = self.script.pop(0)

        class Stream:
            def __enter__(self):
                if isinstance(item, Exception):
                    raise item
                return NS(get_final_message=lambda: item)

            def __exit__(self, *a):
                return False

        return Stream()


def prover(h, script, **kw):
    client = FakeClient(script)
    return agent.Prover(h, client=client, log=lambda m: None, **kw), client


def test_agent_explores_then_proves(h):
    script = [
        message(block("text", text="looking"), block("tool_use", id="1", name="run_lean", input={"code": "#check 1", "keep": True})),
        message(block("tool_use", id="2", name="check_proof", input={"proof": "bad"})),
        message(block("tool_use", id="3", name="check_proof", input={"proof": "good"})),
    ]  # fmt: skip
    p, client = prover(h, script)
    outcomes = {"bad": lean.Outcome(False, "error: x"),
                "good": lean.Outcome(True, "", "AUDIT", ["back_seq_one"])}  # fmt: skip
    with (
        mock.patch.object(lean.Session, "run", return_value="ok") as run,
        mock.patch.object(
            lean.Session, "check", side_effect=lambda proof: (outcomes[proof], "kept\n\n" + proof)
        ),
    ):
        r = p.run("go")
    assert r.proved
    run.assert_called_once_with("#check 1", keep=True)
    # The recorded proof is the kept blocks, then what was submitted.
    assert (r.proof, r.audit, r.uses, r.turns) == ("kept\n\ngood", "AUDIT", ["back_seq_one"], 3)
    req = client.requests[0]
    assert req["model"] == "claude-opus-5-5"
    assert req["thinking"] == {"type": "adaptive"}
    assert req["output_config"] == {"effort": "high"}
    assert req["extra_body"] == {"fallbacks": "default"}
    assert agent.FALLBACK_BETA in req["betas"]
    assert req["system"][0]["cache_control"] == {"type": "ephemeral"}
    assert all(t["eager_input_streaming"] for t in req["tools"])
    second = client.requests[2]["messages"][-1]["content"][0]
    assert (second["is_error"], second["content"]) == (True, "error: x")


def test_agent_refusal(h):
    p, _ = prover(h, [message(block("text", text="no"), stop="refusal")])
    r = p.run("go")
    assert not r.proved
    assert "declined" in r.reason


def test_agent_says_false(h):
    said = message(block("text", text="This contract is false: n = -1."), stop="end_turn")
    p, _ = prover(h, [said])
    r = p.run("go")
    assert not r.proved
    assert "false" in r.reason


def test_agent_nudged_once_then_stops(h):
    idle = message(block("text", text="thinking aloud"), stop="end_turn")
    p, client = prover(h, [idle, idle])
    assert p.run("go").turns == 2
    assert "check_proof" in client.requests[1]["messages"][-1]["content"]


def test_agent_truncation_invalid_input_and_turn_limit(h):
    cut = message(
        block("tool_use", id="1", name="check_proof", input={"proof": "x"}), stop="max_tokens"
    )
    bad = message(block("tool_use", id="2", name="check_proof", input={"oops": 1}))
    p, client = prover(h, [cut, bad, ValueError("bad json")], max_turns=3)
    r = p.run("go")
    assert not r.proved
    assert "turn limit" in r.reason
    assert "max_tokens" in client.requests[1]["messages"][-1]["content"][0]["content"]
    second = json.loads(client.requests[2]["messages"][-1]["content"][0]["content"])
    assert second["INVALID_INPUT"] == "missing proof"


@pytest.mark.parametrize(
    ("name", "inp", "problem"),
    [
        ("read_file", {"path": "a"}, None),
        ("nope", {}, "unknown tool nope"),
        ("read_file", "x", "the input is not an object"),
        ("read_file", {"path": 1}, "path must be a string"),
        ("read_file", {"path": "a", "offset": "1"}, "offset must be an integer"),
        ("run_lean", {"code": "x", "keep": "yes"}, "keep must be true or false"),
        ("run_lean", {"code": "x", "keep": False}, None),
    ],
)
def test_tool_input_validation(name, inp, problem):
    assert agent._valid(NS(name=name, input=inp)) == problem


def test_read_and_search_stay_inside_the_repository(h):
    assert "cannot read" in agent.read_file("../etc/passwd")
    assert "cannot read" in agent.read_file("Makefile")
    assert "cannot search" in agent.search("x", "/")
    text = agent.read_file("books/Books/Contracts/Contract.lean", 1, 3)
    assert text.startswith("     1\timport Books.Lib.Invariant")
    assert "lines in all" in text
    assert "Contract.lean" in agent.search("def Accepts", "books/Books/Contracts")
    assert agent.search("zzz_no_such_text_zzz", "books/Books/Contracts/runtime") == "no matches"
    p, _ = prover(h, [])
    assert not p.tool(NS(name="read_file", input={"path": "books/Books/Contracts/Contract.lean"}))[
        1
    ]
    assert not p.tool(NS(name="search", input={"pattern": "Accepts"}))[1]


def test_clip():
    assert agent._clip("abc", 10) == "abc"
    assert "60 characters omitted" in agent._clip("x" * 100, 40)


def test_prompts(h):
    system = agent.system_prompt()
    assert "theorem proof : Statement" in system
    assert "def Accepts" in system
    assert "loopHead" in system
    # The program logic: how to use it, its rules, and a worked proof.
    assert "## Typed contracts through the program logic" in system
    assert "* `method_call` (Rules/Call.lean)" in system
    assert "theorem back_if_else " in system
    assert "holdsAt_of_triples (HeapWorld.frameFree _)" in system
    first = agent.first_message(h, {"sum.rb": "def f; end"}, "3 inputs", "LOOK")
    assert "Arith.sum_to" in first
    assert "### sum.rb" in first
    assert "(none)" in first
    assert "HEADER" in first


def test_transcript():
    msgs = [{"role": "assistant", "content": [NS(model_dump=lambda **kw: {"type": "text"})]}]
    assert json.loads(agent.transcript_json(msgs))[0]["content"] == [{"type": "text"}]


# ── the command line ─────────────────────────────────────────────────────────


def test_saved_proof(tmp_path):
    path = tmp_path / "X.lean"
    assert cli.saved_proof(str(path)) is None
    path.write_text("no markers")
    assert cli.saved_proof(str(path)) is None


def test_rel():
    assert cli.rel("/definitely/elsewhere/x") == "/definitely/elsewhere/x"
    assert cli.rel(os.path.join(os.getcwd(), "a")) == "a"


# ── the compiled header, and what the agent keeps ────────────────────────────

SESSION_HEADER = """import Books.Contracts.Contract

/-! doc -/
namespace Books.Contracts.Proved.ArithSumTo
open RubyCore Books

set_option maxHeartbeats 0

/-- The precondition. -/
def pre : Expr := x
"""


class FakeLean:
    """`lean.lean`: fails on text containing one of `fail`, and writes the module's
    compiled file when asked to compile one."""

    def __init__(self, *fail):
        self.fail = fail
        self.calls: list[tuple[str, str | None]] = []

    def __call__(self, text, timeout=900, module=None):
        self.calls.append((text, module))
        if any(f in text for f in self.fail):
            return 1, "Proof.lean:9:0: error: no"
        if module:
            path = lean.module_file(module, ".olean.tmp")
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as fh:
                fh.write("compiled")
        return 0, ""

    def modules(self):
        return [m for _, m in self.calls if m]


@pytest.fixture
def sh() -> lean.Header:
    return lean.Header("ArithSumTo", ["n"], S[:1], SESSION_HEADER, contract())


def test_preamble(sh):
    assert lean.preamble(sh) == (
        "namespace Books.Contracts.Proved.ArithSumTo\nopen RubyCore Books\n\n"
        "set_option maxHeartbeats 0"
    )
    assert lean.preamble(lean.Header("X", [], [], "no namespace", contract())) == ""


def test_session_compiles_the_header_once(sh):
    fake = FakeLean()
    with mock.patch.object(lean, "lean", fake):
        assert "no messages" in lean.Session(sh).run("#check 1")
        assert "no messages" in lean.Session(sh).run("#check 2")
    header, first, second = fake.calls
    assert header[1].startswith("ContractHeaders.H")
    assert header[0] == SESSION_HEADER + "\nend Books.Contracts.Proved.ArithSumTo\n"
    assert first[0].startswith(f"import {header[1]}\n\nnamespace Books.Contracts.Proved.ArithSumTo")
    assert first[0].endswith("#check 1\n\nend Books.Contracts.Proved.ArithSumTo\n")
    assert first[1] is None
    assert second[1] is None
    assert os.path.exists(lean.module_file(header[1], ".olean"))
    assert not os.path.exists(lean.module_file(header[1], ".olean.tmp"))


def test_session_keeps_what_checks(sh):
    fake = FakeLean("BAD")
    with mock.patch.object(lean, "lean", fake):
        s = lean.Session(sh)
        assert "KEPT: block 1" in s.run("theorem a : True := trivial", keep=True)
        assert "NOT KEPT" in s.run("theorem b : BAD", keep=True)
        assert "refused" in s.run("theorem c : True := sorry", keep=True)
        assert "KEPT: block 2" in s.run("theorem d : True := a", keep=True)
        s.run("#check d")
    assert s.kept == ["theorem a : True := trivial", "theorem d : True := a"]
    header, layer1, _bad, layer2 = fake.modules()
    assert layer1.startswith("ContractHeaders.K")
    texts = {m: t for t, m in fake.calls if m}
    assert texts[layer1].startswith(f"import {header}\n")
    assert texts[layer2].startswith(f"import {layer1}\n")
    assert fake.calls[-1][0].startswith(f"import {layer2}\n")
    # Sorry is refused only in what is kept.
    with mock.patch.object(lean, "lean", fake):
        assert "refused" not in s.run("example : True := sorry")


def test_session_check(sh):
    fake = FakeLean("BAD")
    full = mock.Mock(return_value=lean.Outcome(True, "", "AUDIT"))
    with mock.patch.object(lean, "lean", fake), mock.patch.object(lean, "check", full):
        s = lean.Session(sh)
        s.run("theorem a : True := trivial", keep=True)
        o, whole = s.check("theorem proof : BAD")
        assert not o.ok
        assert "error" in o.messages
        full.assert_not_called()
        o, whole = s.check("theorem proof : Statement := x")
    assert o.ok
    assert whole == "theorem a : True := trivial\n\ntheorem proof : Statement := x"
    assert full.call_args[0][1] == whole
    quick = fake.calls[-1][0]
    assert quick.count("end Books.Contracts.Proved.ArithSumTo") == 1
    assert "contract_holds" in quick
    full.return_value = lean.Outcome(False, "Proof.lean:1:0: error: z")
    with mock.patch.object(lean, "lean", fake), mock.patch.object(lean, "check", full):
        o, _ = s.check("theorem proof : Statement := x")
        assert "not as one file" in o.messages
        o, _ = s.check("axiom x : False")
    assert "may not contain" in o.messages


def test_session_without_a_compiled_header(sh):
    fake = FakeLean("namespace Books.Contracts.Proved.ArithSumTo\nopen")
    with mock.patch.object(lean, "lean", fake):
        s = lean.Session(sh)
        assert "not kept: the header did not compile" in s.run(
            "theorem a : True := trivial", keep=True
        )
        s.run("#check 1")
    assert fake.calls[-1][1] is None
    assert fake.calls[-1][0].startswith(SESSION_HEADER)
