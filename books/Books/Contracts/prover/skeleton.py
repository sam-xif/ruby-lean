"""The standard proof of a typed contract through the program logic, written by
the prover rather than the agent.

A proof through the logic has the same parts for every contract
(`Books/ProgramLogic/README.md`): a derivation of the method's body, the method's
specification from it (`spec_of_body_self`), one derivation for each of the
contract's three programs, and `holdsAt_of_triples_locals` to put them together,
after reading the arguments' Integer values from their types. `derive_triple`
builds each derivation and `logic_vc` does the routine part of what it leaves. The
only parts that depend on what the method computes are two definitions:

* `result`, the method's answer as a function of the Integers the statement
  quantifies over, which this module reads off the method's body when the body
  is Integer arithmetic on the parameters and their fields (`evaluate`);
* `Pin`, what the precondition program establishes, read off it the same way.

When the prover can write both, and `logic_vc` closes every goal, the proof is
complete and no agent is needed. Otherwise the proof is handed to the agent with
`sorry` in place of what is missing (`Skeleton.holes`) and Lean's messages, so the
agent works only on those.

The statement must be typed (`typed.py`, `types.py`), with Integer and object
arguments and an Integer result.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from . import lean


@dataclass
class Skeleton:
    """A proof, and what in it the prover could not write."""

    text: str
    holes: list[str] = field(default_factory=list)


# ── reading the model's printed `Expr` ───────────────────────────────────────

TOKEN = re.compile(r'\s*(?:(\()|(\))|(\[)|(\])|(,)|("(?:[^"\\]|\\.)*")|(-?\d+)|([^\s()\[\],"]+))')


def parse(text: str):
    """A printed term as nested lists: an application is a list of its head and
    arguments; `[...]` is `("list", items)`; a string literal is a `str` with its
    quotes; a numeral an `int`."""
    toks = []
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m or m.end() == pos:
            if text[pos:].strip() == "":
                break
            raise ValueError(f"cannot read the term at {text[pos : pos + 20]!r}")
        pos = m.end()
        kind = m.lastindex
        toks.append((kind, m.group(kind)))
    out, k = _app(toks, 0, stop=())
    if k != len(toks):
        raise ValueError("trailing text in the term")
    return out


def _app(toks, k, stop):
    items = []
    while k < len(toks) and toks[k][0] not in stop:
        item, k = _atom(toks, k)
        items.append(item)
    return (items[0] if len(items) == 1 else items), k


def _atom(toks, k):
    kind, text = toks[k]
    if kind == 1:  # (
        inner, k = _app(toks, k + 1, stop=(2,))
        return inner, k + 1
    if kind == 3:  # [
        elems, k = [], k + 1
        while toks[k][0] != 4:
            e, k = _app(toks, k, stop=(4, 5))
            elems.append(e)
            if toks[k][0] == 5:
                k += 1
        return ("list", elems), k + 1
    if kind == 6:
        return text, k + 1
    if kind == 7:
        return int(text), k + 1
    return text, k + 1


def _head(t) -> str | None:
    if isinstance(t, list) and t and isinstance(t[0], str):
        return t[0].removeprefix("RubyCore.")
    if isinstance(t, str) and not t.startswith('"'):
        return t.removeprefix("RubyCore.")
    return None


ARITH = {"+": "+", "-": "-", "*": "*"}
COMPARE = {"<": "<", "<=": "≤", ">": ">", ">=": "≥", "==": "="}


class Unsupported(Exception):
    pass


def evaluate(term, env: dict[str, str], readers: dict[tuple[str, str], str]) -> str:
    """`term` as a Lean expression over the statement's Integers. `env` gives an
    Integer parameter's Integer, or an object parameter's slot as `slot:j`;
    `readers` gives `(slot, method)`'s field value. Integer arithmetic gives an
    `Int`, a comparison a `Prop`, `true` `True`; anything else is unsupported."""
    h = _head(term)
    if h == "Expr.seq":
        items = term[1][1]
        if not items:
            raise Unsupported("an empty sequence")
        return evaluate(items[-1], env, readers)
    if h == "Expr.tru":
        return "True"
    if h == "Expr.if'" and _head(term[3]) == "some":
        c = evaluate(term[1], env, readers)
        a, b = evaluate(term[2], env, readers), evaluate(term[3][1], env, readers)
        return f"(if {c} then {a} else {b})"
    if h == "Expr.int":
        n = term[1]
        return f"({n})" if n < 0 else str(n)
    if h == "Expr.var" and _head(term[1]) == "VarKind.lvar":
        name = term[2].strip('"')
        if name in env and not env[name].startswith("slot:"):
            return env[name]
        raise Unsupported(f"the local `{name}`")
    if h == "Expr.send":
        recv, op, args = term[1], term[2].strip('"'), term[3][1]
        if _head(recv) != "some":
            raise Unsupported(f"a call to `{op}` without a receiver")
        r = recv[1]
        if not args and _head(r) == "Expr.var":
            name = r[2].strip('"')
            if env.get(name, "").startswith("slot:"):
                key = (env[name][5:], op)
                if key in readers:
                    return readers[key]
                raise Unsupported(f"`{name}.{op}`, which is not a field reader")
        if len(args) == 1 and (op in ARITH or op in COMPARE):
            a, b = evaluate(r, env, readers), evaluate(args[0], env, readers)
            if op in ARITH:
                return f"({a} {ARITH[op]} {b})"
            return f"({a} {COMPARE[op]} {b})"
        raise Unsupported(f"the call `{op}`")
    raise Unsupported(f"the expression `{h}`")


# ── what the header gives ────────────────────────────────────────────────────


def _def_term(text: str, name: str) -> str | None:
    m = re.search(rf"^def {name} : Expr :=\n(.*?)\n\n", text, re.MULTILINE | re.DOTALL)
    return m.group(1) if m else None


def _readers(text: str) -> dict[tuple[str, str], str]:
    """`reader_meth`'s table, from the header: (slot, method) to the field's value."""
    out = {}
    for m in re.finditer(r'^theorem reader_(\w+) .*?Spec \(ObjWorld P\) "([^"]+)".*?∈ \[(.*?)\] ∧',
                         text, re.MULTILINE | re.DOTALL):  # fmt: skip
        meth = m.group(2)
        for slot, val in re.findall(r"\(P\.arg (\d+), (\w+)\)", m.group(3)):
            out[(slot, meth)] = val
    return out


def _facts(text: str) -> tuple[list[str], list[str]]:
    ops = re.findall(r"^theorem (int_\w+) : IntBinop W", text, re.MULTILINE)
    readers = re.findall(r"^theorem (reader_\w+) [({]", text, re.MULTILINE)
    return ops, readers


def _method_params(text: str) -> list[str] | None:
    m = re.search(
        r'^theorem method_entry : MethodEntry W ownerV "[^"]+" \[(.*?)\] methBody',
        text,
        re.MULTILINE,
    )
    if not m:
        return None
    return re.findall(r'"([^"]+)"', m.group(1))


def _strings(names: list[str]) -> str:
    return "[" + ", ".join(f'"{n}"' for n in names) + "]"


# ── the proof ────────────────────────────────────────────────────────────────


def generate(h: lean.Header) -> Skeleton | None:
    """The standard proof for `h`, or None if its statement is not of the shape
    this module writes proofs for."""
    c = h.contract
    t = c.get("typed") or {}
    if not h.typed or t.get("returns") != ".int" or "method_entry" not in h.text:
        return None
    params, types, arrays, args, _ = lean.typed_params(c)
    if arrays or any(ty != "Value" for ty in types):
        return None
    objs = lean.world_objects(c)
    meth_params = _method_params(h.text)
    if meth_params is None or len(meth_params) != len(c["params"]):
        return None
    ints = " ".join(params)
    binder = f"({ints} : Int)" if params else ""
    holes: list[str] = []

    # The arguments, with each Integer as the statement's Value of it.
    int_args = [a if a.startswith("slot m₀ ") else f".int {a}" for a in args]
    arglist = "[" + ", ".join(lean.placement_args(int_args, "P.arg")) + "]"
    # With object arguments, every theorem is for any placement `P` of them, so the
    # proof is of the strong statement.
    if objs:
        vals = " ".join(f"(.int {v})" for v in lean.world.obj_vals(objs))
        pbinder = f"{binder} (P : Placement m₀ (argObjects {vals}))".lstrip()
        papp = f"{ints} P".lstrip()
        world_def = "ObjWorld P"
        sub = "(objWorld_sub P)"
    else:
        pbinder, papp = binder, ints
        world_def, sub = "W", None

    def mono(kind: str, fact: str) -> str:
        return f"{kind}.mono {sub} {fact}" if sub else fact

    ops, readers = _facts(h.text)
    facts = [f"  have := {mono('IntBinop', o)}" for o in ops]
    facts += [f"  have := {r} P" for r in readers] if objs else []
    facts_text = "\n".join(facts)

    # What the method answers, read off its body.
    env = {}
    for name, a in zip(meth_params, int_args, strict=True):
        env[name] = f"slot:{a.split()[-1]}" if a.startswith("slot m₀ ") else a.removeprefix(".int ")
    table = _readers(h.text)
    try:
        body = parse(_def_term(h.text, "methBody") or "")
        result = f".int {evaluate(body, env, table)}"
    except (Unsupported, ValueError) as e:
        result = "sorry"
        holes.append(f"`result`: the method's answer ({e})")

    # What the precondition establishes.
    pre_env = dict(zip(t["pre_params"], int_args, strict=False))
    pre_env = {k: (f"slot:{v.split()[-1]}" if v.startswith("slot m₀ ") else v.removeprefix(".int "))
               for k, v in pre_env.items()}  # fmt: skip
    try:
        pin = evaluate(parse(_def_term(h.text, "preProgram") or ""), pre_env, table)
    except (Unsupported, ValueError) as e:
        pin = "sorry"
        holes.append(f"`Pin`: what the precondition program establishes ({e})")

    n = len(c["params"])
    ps = _strings(meth_params)
    pre_ps, post_ps = _strings(t["pre_params"]), _strings(t["post_params"])
    arg_names = _strings([f"__contract_a{i}" for i in range(n)])
    with_pin = pin != "True"
    pin_pre = f" ∧ Pin {ints}" if with_pin else ""
    hpin = f" (hpin : Pin {ints})" if with_pin else ""
    # What the call establishes of its answer, for the postcondition: the answer,
    # and the precondition's fact, which the postcondition may need.
    answer = f"v = result {ints}" + pin_pre

    typed_simp = (
        "simp only [Placements.machine_placement, Placements.arg_placement, Typed, denM] at ht'"
    )
    if objs:
        objects_line = "  have hw : ObjWorld P (idle P.machine) := PlacedWorld.of_placement P"
        reads = []
        for o in objs:
            ivars = ", ".join(f'("{iv}", {v})' for iv, v in reversed(o.fields))
            reads.append(
                f"  have h{o.slot} : ∀ x, ivarOf P.machine.heap (P.arg {o.slot}) x =\n"
                f"      (([{ivars}].find? (·.1 == x)).map (·.2)).getD .nil :=\n"
                f"    P.ivarOf_arg hw (i := {o.slot}) (by simp)"
            )
        spines = ", ".join(f"h{o.slot}" for o in objs)
        typed_lines = "\n".join(reads) + (
            f"\n  have ht' := ht\n  {typed_simp}\n"
            f"  simp only [denSpineFrom, {spines}] at ht'\n  simp [List.find?, denM] at ht'"
        )
        frame = "PlacedWorld.frameFree _ _"
    else:
        objects_line = "  have hw : W (idle P.machine) := (PlacedWorld.of_placement P).1"
        typed_lines = f"  have ht' := ht\n  {typed_simp}"
        frame = "HeapWorld.frameFree _"
    root = "(rootClean_grow _) hw"
    obtains = "\n".join(
        f"  obtain ⟨{p}, rfl⟩ : ∃ i, {p} = .int i := by cases {p} <;> simp_all [isIntV]"
        for p in params
    )

    text = f"""/-! The standard proof, written by the prover (`prover/skeleton.py`). -/

/-- The world of the proof, at the statement's Integers. -/
abbrev IW {pbinder} : Assn := {world_def}

/-- What the method answers. -/
def result {binder} : Value := {result}

/-- What the precondition program establishes. -/
def Pin {binder} : Prop := {pin}

theorem method_body {pbinder} (args : List Value) :
    Derivable registry (IW {papp})
      (fun m => Entered {ps} args m ∧ LocalsAt ({ps}.zip args) m ∧
        m.currentFrame.self = ownerV ∧ args = {arglist}{pin_pre}) methBody
      (fun v _ => v = result {ints}) := by
{facts_text}
  derive_triple
  all_goals (simp only [result, Pin] at *; logic_vc)

theorem method_spec {pbinder} :
    Spec (IW {papp}) "{c["method"]}" Unit
      (fun _ v args _ => v = ownerV ∧ args = {arglist}{pin_pre})
      (fun _ _ _ w _ => w = result {ints}) :=
  spec_of_body_self ({frame}) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (by decide) ({"MethodEntry.mono " + sub + " method_entry" if sub else "method_entry"})
    (fun _ _ _ h => by rw [{"h.1" if with_pin else "h"}]; rfl) (fun _ args => (method_body {papp} args).sound)

theorem pre_triple {pbinder} :
    Derivable registry (IW {papp})
      (fun m => Entered {pre_ps} {arglist} m ∧ LocalsAt ({pre_ps}.zip {arglist}) m ∧ True) pre
      (fun v _ => v.truthy = true → Pin {ints}) := by
{facts_text}
  simp only [pre, preProgram, body, List.drop, Pin]
  derive_triple
  all_goals logic_vc

theorem call_triple {pbinder}{hpin} :
    Derivable registry (IW {papp})
      (fun m => TopLevel m ∧ Entered (argNames {n}) {arglist} m ∧
        LocalsAt ((argNames {n}).zip {arglist}) m ∧ True)
      call (fun v _ => {answer}) := by
  have := {mono("TopConst", "owner_const")}
  have := method_spec {papp}
  simp only [call, callProgram, body, List.drop, show argNames {n} = {arg_names} from rfl]
  derive_triple
  all_goals logic_vc

theorem post_triple {pbinder} (v : Value) :
    Derivable registry (IW {papp})
      (fun m => Entered {post_ps} ({arglist} ++ [v]) m ∧
        LocalsAt ({post_ps}.zip ({arglist} ++ [v])) m ∧ {answer})
      post (fun w _ => w.truthy = true) := by
{facts_text}
  simp only [post, postProgram, body, List.drop, List.cons_append, List.nil_append]
  derive_triple
  all_goals (simp only [result{", Pin" if with_pin else ""}] at *; logic_vc)

theorem proof : StrongStatement := by
  intro {" ".join([*params, "P", "ht"])}
{objects_line}
{typed_lines}
{obtains}
  exact holdsAt_of_triples_locals ({frame}) {root}
    (fun _ => True) (fun _ _ _ h => h) trivial (Pin {ints}) (fun v _ => {answer})
    (fun _ _ _ _ h => h) (by decide) (by decide) (by simp only [List.length]; decide)
    (fun _ => (pre_triple {papp}).sound)
    (fun _ {"hpin" if with_pin else "_"} => (call_triple {papp}{" hpin" if with_pin else ""}).sound)
    (fun _ v hv => {"hv.1" if with_pin else "hv"} ▸ den_int _)
    (fun v => (post_triple {papp} v).sound) ht
"""
    return Skeleton(text, holes)
