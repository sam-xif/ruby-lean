"""The standard proof the prover writes (`skeleton.py`)."""

from __future__ import annotations

import pytest
from prover import lean, skeleton
from prover.tests.test_prover import object_contract


def lvar(name: str) -> str:
    return f'(RubyCore.Expr.var (RubyCore.VarKind.lvar) "{name}")'


def send(recv: str, op: str, args: list[str]) -> str:
    return f'(RubyCore.Expr.send (some {recv}) "{op}" [{", ".join(args)}] none)'


READERS = {("0", "x"): "p_x", ("0", "y"): "p_y"}
ENV = {"p": "slot:0", "n": "n"}


def ev(text: str) -> str:
    return skeleton.evaluate(skeleton.parse(text), ENV, READERS)


def test_reading_terms():
    t = skeleton.parse(send(lvar("p"), "x", []))
    assert t[0] == "RubyCore.Expr.send"
    assert t[2] == '"x"'
    assert t[3] == ("list", [])
    assert skeleton.parse("RubyCore.Expr.int (-3)") == ["RubyCore.Expr.int", -3]


def test_integer_arithmetic_on_fields_and_parameters():
    body = send(send(lvar("p"), "x", []), "*", [lvar("n")])
    assert ev(body) == "(p_x * n)"
    assert ev(send(lvar("n"), ">=", ["(RubyCore.Expr.int 0)"])) == "(n ≥ 0)"
    assert ev("RubyCore.Expr.seq [RubyCore.Expr.nil, RubyCore.Expr.tru]") == "True"
    assert ev("RubyCore.Expr.int (-2)") == "(-2)"
    cond = send(send(lvar("p"), "x", []), ">", [lvar("n")])
    branch = f"(RubyCore.Expr.if' {cond} {lvar('n')} (some (RubyCore.Expr.int 0)))"
    assert ev(branch) == "(if (p_x > n) then n else 0)"


@pytest.mark.parametrize(
    ("text", "why"),
    [
        (send(lvar("p"), "z", []), "not a field reader"),
        (lvar("total"), "the local `total`"),
        (send(lvar("n"), "/", ["(RubyCore.Expr.int 2)"]), "the call `/`"),
        ("(RubyCore.Expr.if' RubyCore.Expr.tru RubyCore.Expr.nil none)", "Expr.if'"),
        (
            "(RubyCore.Expr.if' RubyCore.Expr.tru RubyCore.Expr.nil (some (RubyCore.Expr.int 1)))",
            "Expr.nil",
        ),
    ],
)
def test_what_is_left_to_the_agent(text, why):
    with pytest.raises(skeleton.Unsupported, match=why):
        ev(text)


HEADER = """
def methBody : Expr :=
  {body}

theorem method_entry : MethodEntry W ownerV "dot" ["p", "n"] methBody := by
  sorry

def preProgram : Expr :=
  RubyCore.Expr.seq [{pre}]

theorem int_mul : IntBinop W "*" (fun x y => .int (x * y)) := sorry

theorem reader_x {{p_x p_y : Value}} (P : Placement m₀ (argObjects p_x p_y)) :
    Spec (ObjWorld P) "x" (List (String × Value) × Value)
      (fun g s args m => (s, g.2) ∈ [(P.arg 0, p_x)] ∧ args = [] ∧ LocalsAt g.1 m)
      (fun g _ _ w m => w = g.2 ∧ LocalsAt g.1 m) :=
  sorry
"""


def object_header(body: str, pre: str = "RubyCore.Expr.tru") -> lean.Header:
    c = object_contract()
    return lean.Header("PlaneDot", ["p_x", "p_y", "n"], [], HEADER.format(body=body, pre=pre), c,
                       types=["Value", "Value", "Value"], typed=True)  # fmt: skip


def test_the_standard_proof_for_an_object_argument():
    h = object_header(send(send(lvar("p"), "x", []), "*", [lvar("n")]))
    sk = skeleton.generate(h)
    assert sk.holes == []
    text = sk.text
    # Every part is for any placement `P` of the object argument: the proof is of
    # the strong statement.
    placement = "(p_x p_y n : Int) (P : Placement m₀ (argObjects (.int p_x) (.int p_y)))"
    assert f"abbrev IW {placement} : Assn := ObjWorld P" in text
    assert f"theorem method_body {placement} (args : List Value) :" in text
    assert "def result (p_x p_y n : Int) : Value := .int (p_x * n)" in text
    assert "def Pin (p_x p_y n : Int) : Prop := True" in text
    assert "have := IntBinop.mono (objWorld_sub P) int_mul" in text
    assert "have := reader_x P" in text
    assert "args = [P.arg 0, .int n]) methBody" in text
    assert 'show argNames 2 = ["__contract_a0", "__contract_a1"] from rfl' in text
    assert "theorem proof : StrongStatement := by\n  intro p_x p_y n P ht" in text
    assert "P.ivarOf_arg hw (i := 0) (by simp)" in text
    assert "obtain ⟨n, rfl⟩ : ∃ i, n = .int i" in text
    assert "(fun _ _ => (call_triple p_x p_y n P).sound)" in text
    assert "slot m₀" not in text
    assert "sorry" not in text


def test_a_branch_is_an_if_and_the_precondition_reaches_the_postcondition():
    cond = send(send(lvar("p"), "x", []), ">", [lvar("n")])
    body = f"(RubyCore.Expr.if' {cond} {lvar('n')} (some (RubyCore.Expr.int 0)))"
    h = object_header(body, pre=send(lvar("n"), ">=", ["(RubyCore.Expr.int 0)"]))
    sk = skeleton.generate(h)
    assert sk.holes == []
    text = sk.text
    assert "def result (p_x p_y n : Int) : Value := .int (if (p_x > n) then n else 0)" in text
    assert "def Pin (p_x p_y n : Int) : Prop := (n ≥ 0)" in text
    # The call's answer carries the precondition's fact to the postcondition.
    assert "call (fun v _ => v = result p_x p_y n ∧ Pin p_x p_y n)" in text
    assert "m ∧ v = result p_x p_y n ∧ Pin p_x p_y n)\n      post" in text
    assert "(fun _ v hv => hv.1 ▸ den_int _)" in text


def test_what_the_prover_cannot_read_is_a_hole():
    h = object_header(lvar("total"))
    sk = skeleton.generate(h)
    assert sk.holes == ["`result`: the method's answer (the local `total`)"]
    assert "def result (p_x p_y n : Int) : Value := sorry" in sk.text


def test_only_typed_integer_results():
    h = object_header(lvar("n"))
    h.contract["typed"]["returns"] = "(.arrayOf .int)"
    assert skeleton.generate(h) is None
