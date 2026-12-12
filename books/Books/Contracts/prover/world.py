"""The facts a typed contract's proof takes from the program's machine `m₀`,
written into the header so that neither the agent nor a person writes them.

A proof through the program logic (`Books/ProgramLogic/`) needs a few facts about
`m₀`: that no enumerator runs in it, the constant that names the method's owner,
that calling the method enters its body, and what the builtins the programs call
do: Integer operators, and some Array methods on the first array argument. Each
is one kernel evaluation with the rest of the machine unknown. The kernel
reduces `m₀` again in every declaration that needs it, so they are one
declaration, `world_dispatch`, and the forms the logic's rules take
(`TopConst`, `MethodEntry`, `IntBinop`, `Spec`) are instances of lemmas proved
once for any heap.

Which facts to state is read from the programs: an operator or an Array method
named in one of them. A candidate the kernel does not confirm is left out, so a
header always compiles; every fact is checked before it is written.

A contract with object arguments (`types.py`) also gets them: `argObjects`, the
objects the statement places after the arrays, as a function of their fields'
values, and `ObjWorld`, the world with them in it (`Worlds/ObjectArg.lean`). For
each method the programs call that one of the objects' classes defines as a
field read (`def x = @x`), one dispatch fact per object that has it joins
`world_dispatch`, and `reader_x` specifies the method on all of them at once:
its ghost is which argument, and the caller's locals.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass

# Names the generated block defines, which the agent's proof must not reuse.
NAMES = {
    "W", "ownerV", "methDef", "methBody", "world_dispatch", "rootClean_world", "owner_const",
    "method_entry", "int_add", "int_sub", "int_mul", "int_lt", "int_gt", "int_le", "int_ge",
    "int_eq", "push_spec", "last_spec", "first_spec", "size_spec", "length_spec",
    "empty_spec", "equal_spec", "argObjects", "ObjWorld", "objWorld_sub", "instMeth",
}  # fmt: skip

SITE = "intro m site; cases site <;> intros <;> kernel_rfl"

# Integer operators: the instance's name, the builtin's result for `x op y`, and,
# for a comparison, the logic's form of it with the lemma that rewrites one to
# the other (`Books/ProgramLogic/IntOps.lean`).
OPS = {
    "+": ("int_add", ".int (x + y)", None),
    "-": ("int_sub", ".int (x - y)", None),
    "*": ("int_mul", ".int (x * y)", None),
    "<": ("int_lt", ".bool (compare x y == .lt)", ("ltV", "compare_lt")),
    ">": ("int_gt", ".bool (compare x y == .gt)", ("gtV", "compare_gt")),
    "<=": ("int_le", ".bool (compare x y != .gt)", ("leV", "compare_ne_gt")),
    ">=": ("int_ge", ".bool (compare x y != .lt)", ("geV", "compare_ne_lt")),
    "==": ("int_eq", ".bool (x == y)", ("eqV", "int_beq")),
}

# Array methods without arguments on the first array argument: the instance's
# name and the result, as a function of the elements `xs`.
READERS = {
    "last": ("last_spec", "xs.back?.getD .nil"),
    "first": ("first_spec", "xs[0]?.getD .nil"),
    "size": ("size_spec", ".int xs.size"),
    "length": ("length_spec", ".int xs.size"),
    "empty?": ("empty_spec", ".bool xs.isEmpty"),
}

ARR = "slot m₀ 0"
HEAP = "{ m with heap := grownHeap m₀.heap extra }"


@dataclass
class Obj:
    """An object argument: its slot, its class, and its fields with the statement's
    parameter for each value."""

    slot: int
    cls: str
    fields: list[tuple[str, str]]  # (ivar, parameter)


@dataclass
class Fact:
    """One conjunct of `world_dispatch`, and the declaration made from it.
    `instance(ref)` is that declaration, given how to name the conjunct."""

    statement: str
    tactic: str
    instance: Callable[[str], str]


def path(i: int, n: int) -> str:
    """The projection that names conjunct `i` of `n`."""
    return "world_dispatch" + ".2" * i + (".1" if i < n - 1 else "")


def root_clean() -> Fact:
    return Fact(
        "Checker.Soundness.rootCleanB m₀ = true",
        "kernel_rfl",
        lambda ref: (
            f"""/-- No enumerator runs in `m₀`, nor in any machine of the world. -/
theorem rootClean_world (arrays : List (Array Value)) (rest : List RubyCore.Object) :
    Checker.Soundness.RootClean (world m₀ arrays rest) :=
  RootClean.world (Checker.Soundness.rootCleanB_sound {ref}) arrays rest"""
        ),
    )


def owner_const(owner: str) -> Fact:
    return Fact(
        f'∀ extra : List RubyCore.Object,\n      constOwn (grownHeap m₀.heap extra) Boot.objectId "{owner}" = some ownerV',
        "intro _; kernel_rfl",
        lambda ref: (
            f"""/-- The constant `{owner}` names the method's owner. -/
theorem owner_const : TopConst W "{owner}" ownerV := TopConst.of_grownHeap {ref}"""
        ),
    )


def method_entry(method: str, params: list[str]) -> Fact:
    args = [f"a{i}" for i in range(len(params))]
    binders = f"({' '.join(args)} : Value) " if args else ""
    ps = ", ".join(f'"{p}"' for p in params)
    arglist = ", ".join(args)
    statement = (
        f"∀ (m : Machine) (site : SendSite) {binders}(extra : List RubyCore.Object),\n"
        f'      Interp.invoke {HEAP} ownerV site "{method}" [{arglist}] none [] =\n'
        f"        .next (enter {HEAP}\n"
        f'          (methodFrame ownerV "{method}" methDef [{ps}] [{arglist}]) methBody)'
    )
    return Fact(
        statement,
        SITE,
        lambda ref: (
            f"""/-- Calling `{method}` enters its body, with the parameters bound. -/
theorem method_entry : MethodEntry W ownerV "{method}" [{ps}] methBody := by
  refine MethodEntry.of_frame methDef fun m site args ⟨extra, he⟩ hlen => ?_
  match args, hlen with
  | [{arglist}], _ =>
    rw [eq_withHeap (m := m) he]
    exact {ref} m site {" ".join(args) + " " if args else ""}extra"""
        ),
    )


def int_op(op: str) -> Fact:
    name, raw, logic = OPS[op]
    statement = (
        "∀ (m : Machine) (site : SendSite) (x y : Int) (extra : List RubyCore.Object),\n"
        f'      Interp.invoke {HEAP} (.int x) site "{op}" [.int y] none [] =\n'
        f"        .next {{ m with heap := grownHeap m₀.heap extra, ctl := .value ({raw}) }}"
    )
    if logic is None:
        f = f"(fun x y => {raw})"

        def instance(ref: str) -> str:
            return f'theorem {name} : IntBinop W "{op}" {f} := IntBinop.of_grownHeap {ref}'
    else:
        v, lemma = logic

        def instance(ref: str) -> str:
            return (
                f'theorem {name} : IntBinop W "{op}" {v} :=\n'
                f"  (IntBinop.of_grownHeap {ref}).congr fun x y => by rw [{v}, {lemma}]"
            )

    return Fact(statement, SITE, instance)


def _withArr(xs: str = "xs", k: str = "k") -> str:
    return f"withArr m₀.heap m {xs} {k} rest"


def push() -> Fact:
    statement = (
        "∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)\n"
        "        (rest : List RubyCore.Object) (n : Int),\n"
        f'      Interp.invoke ({_withArr()}) ({ARR}) site "push" [.int n] none [] =\n'
        f"        .next {{ {_withArr('(xs ++ #[.int n])', '(k + 1)')} with ctl := .value ({ARR}) }}"
    )
    return Fact(
        statement,
        SITE,
        lambda ref: (
            f"""/-- `arr.push(n)`, on the first array argument: it gains `n`. -/
theorem push_spec : Spec W "push" (Array Value × Int)
    (fun g r args m => r = {ARR} ∧ args = [.int g.2] ∧ ArrAtIn m₀.heap g.1 m)
    (fun g _ _ v m => v = {ARR} ∧ ArrAtIn m₀.heap (g.1 ++ #[.int g.2]) m) :=
  push_spec_of {ref}"""
        ),
    )


def reader(meth: str) -> Fact:
    name, result = READERS[meth]
    statement = (
        "∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)\n"
        "        (rest : List RubyCore.Object),\n"
        f'      Interp.invoke ({_withArr()}) ({ARR}) site "{meth}" [] none [] =\n'
        f"        .next {{ {_withArr()} with ctl := .value ({result}) }}"
    )
    of_g = re.sub(r"\bxs\b", "g.1", result)
    return Fact(
        statement,
        SITE,
        lambda ref: (
            f"""/-- `arr.{meth}`, on the first array argument. It changes nothing, so its
    ghost carries the caller's frames across the call. -/
theorem {name} : Spec W "{meth}" (Array Value × Array Frame)
    (fun g r args m => r = {ARR} ∧ args = [] ∧ ArrAtIn m₀.heap g.1 m ∧ m.frames = g.2)
    (fun g _ _ v m => v = ({of_g}) ∧ ArrAtIn m₀.heap g.1 m ∧ m.frames = g.2) :=
  reader_spec_of {ref}"""
        ),
    )


def equal_self() -> Fact:
    statement = (
        "∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)\n"
        "        (rest : List RubyCore.Object),\n"
        f'      Interp.invoke ({_withArr()}) ({ARR}) site "equal?" [{ARR}] none [] =\n'
        f"        .next {{ {_withArr()} with ctl := .value (.bool true) }}"
    )
    return Fact(
        statement,
        SITE,
        lambda ref: (
            f"""/-- `arr.equal?(arr)`, on the first array argument, is `true`. -/
theorem equal_spec : Spec W "equal?" (Array Value × Array Frame)
    (fun g r args m => r = {ARR} ∧ args = [{ARR}] ∧ ArrAtIn m₀.heap g.1 m ∧ m.frames = g.2)
    (fun g _ _ v m => v = .bool true ∧ ArrAtIn m₀.heap g.1 m ∧ m.frames = g.2) :=
  self_arg_spec_of {ref}"""
        ),
    )


def obj_vals(objs: list[Obj]) -> list[str]:
    return [v for o in objs for _, v in o.fields]


def obj_heap(objs: list[Obj]) -> str:
    return (
        f"{{ m with heap := grownHeap m₀.heap (argObjects {' '.join(obj_vals(objs))} ++ extra) }}"
    )


def obj_entry(objs: list[Obj], o: Obj, meth: str, ivar: str) -> Fact:
    """Calling the field reader `meth` on object argument `o` enters its body."""
    vals = " ".join(obj_vals(objs))
    heap = obj_heap(objs)
    statement = (
        f"∀ (m : Machine) (site : SendSite) ({vals} : Value) (extra : List RubyCore.Object),\n"
        f'      Interp.invoke {heap} (slot m₀ {o.slot}) site "{meth}" [] none [] =\n'
        f"        .next (enter {heap}\n"
        f'          (methodFrame (slot m₀ {o.slot}) "{meth}" (instMeth "{o.cls}" "{meth}") [] [])'
        f' (.var .ivar "{ivar}"))'
    )
    return Fact(statement, SITE, lambda ref: "")


def reader_spec(objs: list[Obj], meth: str, cases: list[tuple[Obj, str, str]]) -> str:
    """`reader_meth`, from the entry facts at `cases` (object, ivar, reference)."""
    vals = " ".join(obj_vals(objs))
    slots = ", ".join(str(o.slot) for o, _, _ in cases)
    values = ", ".join(dict(o.fields)[iv] for o, iv, _ in cases)
    arms = []
    for i, (o, _, ref) in enumerate(cases):
        arms.append(
            f"""  | {i} =>
    intro m site r args hk hc hw hp
    exact field_reader_spec (HeapWorld.frameFree _)
      (MethodEntry.of_objects (instMeth "{o.cls}" "{meth}") fun m site args extra hlen => by
        match args, hlen with | [], _ => exact {ref} m site {vals} extra)
      (fun m hw => by rw [slot, ivarOf_grown hw (by simp)]; rfl) L m site r args hk hc hw hp.2"""
        )
    arms.append(f"  | _ + {len(cases)} => intro _ _ _ _ _ _ _ h; exact absurd h.1 (by omega)")
    arms_text = "\n".join(arms)
    return f"""/-- `{meth}`, a field read, on any object argument that has it: the ghost is which
    one (its index in `[{slots}]`), and the caller's locals, which the call keeps. -/
theorem reader_{ident(meth)} ({vals} : Value) :
    Spec (ObjWorld {vals}) "{meth}" (Nat × List (String × Value))
      (fun g r args m => g.1 < {len(cases)} ∧ r = slot m₀ ([{slots}].getD g.1 0) ∧ args = [] ∧
        LocalsAt g.2 m)
      (fun g _ _ w m => w = [{values}].getD g.1 .nil ∧ LocalsAt g.2 m) := by
  rintro ⟨i, L⟩
  match i with
{arms_text}"""


def ident(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", name)


def named(texts: list[str], name: str) -> bool:
    """Whether a program, as a Lean term, names `name` (as a string literal)."""
    lit = '"' + name.replace("\\", "\\\\").replace('"', '\\"') + '"'
    return any(lit in t for t in texts)


def candidates(contract: dict, texts: list[str], body: str | None,
               readers: dict[tuple[str, str], str] | None = None,
               objs: list[Obj] | None = None) -> list[Fact]:  # fmt: skip
    """The facts worth stating for `contract`, whose programs (and method body,
    when it is known) are `texts`. `readers` maps (class, method) to the
    instance variable a field-reading method reads."""
    facts = [root_clean()]
    owner = contract["owner"]
    simple = "::" not in owner
    if simple:
        facts.append(owner_const(owner))
        if body is not None:
            facts.append(method_entry(contract["method"], contract["params"]))
    facts += [int_op(op) for op in OPS if named(texts, op)]
    if any(leaf["type"] == "IntArray" for leaf in contract["leaves"]):
        if named(texts, "push"):
            facts.append(push())
        facts += [reader(m) for m in READERS if named(texts, m)]
        if named(texts, "equal?"):
            facts.append(equal_self())
    for o in objs or []:
        for (cls, meth), ivar in sorted((readers or {}).items()):
            if cls == o.cls and named(texts, meth) and ivar in dict(o.fields):
                f = obj_entry(objs, o, meth, ivar)
                f.reader = (meth, o, ivar)  # type: ignore[attr-defined]
                facts.append(f)
    return facts


def preamble(contract: dict, body: str | None, objs: list[Obj] | None = None) -> str:
    """The definitions the facts are stated with."""
    owner, method = contract["owner"], contract["method"]
    text = """/-- The world invariant a proof through the program logic uses: the heap is
    `m₀`'s objects, then any others. -/
abbrev W : Assn := HeapWorld m₀.heap
"""
    if objs:
        vals = " ".join(obj_vals(objs))
        placed = ",\n   ".join(
            f'instObj (classIdOf m₀ "{o.cls}") [{", ".join(f"({chr(34)}{iv}{chr(34)}, {v})" for iv, v in reversed(o.fields))}]'
            for o in objs
        )
        text += f"""
/-- The object arguments, as the statement places them, with their fields' values. -/
abbrev argObjects ({vals} : Value) : List RubyCore.Object :=
  [{placed}]

/-- The world with the object arguments: `m₀`'s objects, then them, then any others.
    A proof about the object arguments takes it as its invariant. -/
abbrev ObjWorld ({vals} : Value) : Assn := HeapWorld (grownHeap m₀.heap (argObjects {vals}))

/-- A fact of `W` holds in `ObjWorld` (`TopConst.mono`, `IntBinop.mono`, `MethodEntry.mono`). -/
theorem objWorld_sub ({vals} : Value) : ∀ m, ObjWorld {vals} m → W m :=
  fun _ h => HeapWorld.of_grown h

/-- The instance method `n` of class `k`, as the definitions left it. -/
def instMeth (k n : String) : MethodDef :=
  ((lookupInChain m₀.heap (ancestors m₀.heap (classIdOf m₀ k)) n).map (·.2)).getD default
"""
    if "::" not in owner:
        text += f"""
/-- The method's owner, `{owner}`. -/
def ownerV : Value := (constOwn m₀.heap Boot.objectId "{owner}").getD .nil

/-- `{owner}.{method}`, as the definitions left it. -/
def methDef : MethodDef := ((lookup m₀.heap ownerV "{method}").map (·.2)).getD default
"""
        if body is not None:
            indented = "\n".join("  " + ln for ln in body.splitlines())
            text += f"""
/-- `{owner}.{method}`'s body, as the definitions left it. -/
def methBody : Expr :=
{indented}
"""
    return text


def block(contract: dict, body: str | None, facts: list[Fact],
          objs: list[Obj] | None = None) -> str:  # fmt: skip
    """The generated section of the header: the definitions, `world_dispatch`,
    and the declarations made from it."""
    n = len(facts)
    conj = " ∧\n    ".join(f"({f.statement})" if n > 1 else f.statement for f in facts)
    tactics = "\n".join(f"  · {f.tactic}" for f in facts)
    proof = (
        f"  refine ⟨{', '.join('?_' for _ in facts)}⟩\n{tactics}"
        if n > 1
        else f"  {facts[0].tactic}"
    )
    refs = [path(i, n) if n > 1 else "world_dispatch" for i in range(n)]
    instances = "\n\n".join(
        t for t in (f.instance(r) for f, r in zip(facts, refs, strict=True)) if t
    )
    by_meth: dict[str, list[tuple[Obj, str, str]]] = {}
    for f, r in zip(facts, refs, strict=True):
        if getattr(f, "reader", None):
            meth, o, ivar = f.reader  # type: ignore[attr-defined]
            by_meth.setdefault(meth, []).append((o, ivar, r))
    for meth, cases in by_meth.items():
        instances += "\n\n" + reader_spec(objs or [], meth, cases)
    return f"""/-! ## The world's facts

Generated by the prover from the programs, and checked by the kernel when it wrote
them: what a proof through the program logic (`Books/ProgramLogic/`) takes from
`m₀`. They are one declaration, `world_dispatch`, because the kernel reduces `m₀`
again in each declaration that needs it; the rest are instances of lemmas proved
for any heap. -/

{preamble(contract, body, objs)}
/-- Every fact taken from `m₀`, in one kernel evaluation. -/
theorem world_dispatch :
    {conj} := by
{proof}

{instances}
"""


def single(contract: dict, body: str | None, fact: Fact, i: int) -> str:
    """One candidate alone, with its declaration, for finding which fail."""
    return f"""theorem world_candidate_{i} :
    {fact.statement} := by
  {fact.tactic}

namespace Candidate{i}
{fact.instance(f"world_candidate_{i}")}
end Candidate{i}
"""


def body_probe(contract: dict, m0_def: str, defs_term: str,
               methods: list[tuple[str, str]] = ()) -> str:  # fmt: skip
    """A Lean file that prints the method's body as a term, then its parameters,
    then, for each (class, method) of `methods`, the instance method's body if it
    has no parameters."""
    owner, method = contract["owner"], contract["method"]
    indented = "\n".join("  " + ln for ln in defs_term.splitlines())
    return f"""import Books.Contracts.MachineTerm
import Books.Contracts.Denotation
open RubyCore Books Books.Contracts.Denotation

def defs : Expr :=
{indented}

{m0_def}

#eval IO.println (match lookup m₀.heap ((constOwn m₀.heap Boot.objectId "{owner}").getD .nil) "{method}" with
  | some (_, md) => "BODY\\n" ++ toString (repr md.body) ++ "\\nPARAMS " ++ toString (repr md.params)
  | none => "NONE")
""" + "".join(
        f"""
#eval IO.println (match lookupInChain m₀.heap (ancestors m₀.heap
    ((Checker.Soundness.classNamed? m₀.heap "{k}").getD 0)) "{n}" with
  | some (_, md) => if md.params.isEmpty then "METHOD {k} {n} " ++ toString (repr md.body) else "NOPE"
  | none => "NOPE")
"""
        for k, n in methods
    )


READER = re.compile(r'^METHOD (\S+) (\S+) RubyCore\.Expr\.var \(RubyCore\.VarKind\.ivar\) "(@[A-Za-z_][A-Za-z0-9_]*)"$',
                    re.MULTILINE)  # fmt: skip


def parse_readers(out: str) -> dict[tuple[str, str], str]:
    """The field-reading methods the probe found: (class, method) to the ivar."""
    return {(m.group(1), m.group(2)): m.group(3) for m in READER.finditer(out)}


def method_names(texts: list[str]) -> list[str]:
    """The names a program sends: in a printed `send`, the string just before the
    argument list."""
    return sorted(set(re.findall(r'"([^"\\]+)"\s*\[', "\n".join(texts))))


def parse_body(out: str, params: list[str]) -> str | None:
    """The body the probe printed, if the method takes `params` as required ones."""
    m = re.search(r"^BODY\n(.*?)\nPARAMS ([^\n]*)$", out, re.DOTALL | re.MULTILINE)
    if m is None:
        return None
    want = "[" + ", ".join(f'RubyCore.Param.req "{p}"' for p in params) + "]"
    if " ".join(m.group(2).split()) != want:
        return None
    return m.group(1).rstrip()


ERROR_LINE = re.compile(r":(\d+):\d+: error")


def failing_lines(out: str) -> set[int]:
    return {int(x) for x in ERROR_LINE.findall(out)}


def generate(contract: dict, header: str, end: str, m0_def: str, defs_term: str,
             texts: list[str], run, objs: list[Obj] | None = None) -> str:  # fmt: skip
    """The world section for a header whose text, up to its closing `end`, is
    `header`. `run(text)` elaborates a Lean file and gives (status, messages).
    Only facts the kernel confirms are kept; with none, the section is empty."""
    # The program's own methods are in the definitions: ask about every name sent
    # there; the facts keep only those the contract's programs or body call.
    queries = [(o.cls, n) for o in objs or [] for n in method_names([*texts, defs_term])]
    queries = sorted(set(queries))
    rc, out = run(body_probe(contract, m0_def, defs_term, queries))
    body = parse_body(out, contract["params"]) if rc == 0 else None
    readers = parse_readers(out) if rc == 0 else {}
    if body is not None:
        texts = [*texts, body]
    facts = candidates(contract, texts, body, readers, objs)

    def checks(section: str) -> bool:
        rc, out = run(header + "\n" + section + "\n" + end)
        return rc == 0 and not failing_lines(out)

    section = block(contract, body, facts, objs)
    if checks(section):
        return section
    # Find the candidates that fail, each alone after the header.
    pieces, starts = [], []
    line = header.count("\n") + 2 + preamble(contract, body, objs).count("\n") + 1
    for i, f in enumerate(facts):
        text = single(contract, body, f, i)
        starts.append(line)
        pieces.append(text)
        line += text.count("\n") + 1
    rc, out = run(
        header + "\n" + preamble(contract, body, objs) + "\n" + "\n".join(pieces) + "\n" + end
    )
    bad = failing_lines(out)
    ends = [*starts[1:], line]
    kept = [f for f, a, b in zip(facts, starts, ends, strict=True)
            if not any(a <= n < b for n in bad)]  # fmt: skip
    if rc != 0 and not bad:
        kept = []
    if not kept:
        return ""
    section = block(contract, body, kept, objs)
    return section if checks(section) else ""
