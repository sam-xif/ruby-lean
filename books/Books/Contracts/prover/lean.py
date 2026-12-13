"""The Lean side of a contract: the file that states it, and the check of a proof.

A contract file has three parts:

    header   the two programs as Lean terms of the arguments, `#guard`s that they
             are what the desugarer exports, and `Statement`
    proof    whatever proves `theorem proof : Statement`, written by the agent
    footer   `contract_holds : Statement := proof` and its axiom audit

The header and the footer are written here, never by the agent, so a proof can
only be accepted for the statement the contract says. The footer names both by
their full name from the root, and Lean refuses to redeclare a name, so nothing
in the proof can stand in for either.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import signal
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass, field

from . import world
from .paths import BOOKS, EXPORT_JSON, RUBY, RUBY_LEAN
from .types import IMMEDIATE

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Text a proof may not contain: each either asserts something without proof or
# switches off the kernel's check. The axiom audit would catch the first kind
# too; refusing the text up front gives the agent a clearer reason.
FORBIDDEN = [
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "ofReduceBool",
    "debug.skipKernelTC",
    "implemented_by",
    "extern",
    "#exit",
    "unsafe",
    "Lean.Elab",
    "elab ",
    "macro ",
    "syntax ",
]

# Text that could run code while Lean elaborates the file: `#eval` of an `IO`
# action runs it, and the rest define or run elaborators, tactics or simprocs,
# which can do anything a program can. A proof only has to compute and prove, so
# none of it is needed, and refusing it means a proof sent by someone else, or
# written by the agent after reading a hostile comment, cannot run programs on
# the machine that checks it. `#contract_trace` (`Books/Contracts/Explore.lean`)
# replaces `#eval Books.trace`.
CODE_EXECUTION = [
    "#eval",
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "by_elab",
    "initialize",
    "builtin_initialize",
    "simproc",
    "dsimproc",
    "elab_rules",
    "macro_rules",
    "Lean",
    "IO",
]

LEAN_KEYWORDS = {
    "at", "by", "do", "else", "end", "for", "from", "fun", "have", "if", "import", "in",
    "let", "match", "mut", "namespace", "open", "show", "then", "theorem", "def", "where",
    "with", "Type", "Prop", "Sort", "deriving", "instance", "structure", "class", "section",
    "variable", "universe", "example", "abbrev", "inductive", "calc", "return", "try",
}  # fmt: skip


class ContractError(Exception):
    """A contract that cannot be stated in Lean; the message says why."""


def lean_string(s: str) -> str:
    """`s` as a Lean string literal."""
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append(f"\\x{ord(ch):02x}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_ident(name: str) -> str:
    """A Ruby parameter name as a Lean variable name."""
    name = name.lstrip("_") or "arg"
    name = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if name[0].isdigit() or name in LEAN_KEYWORDS:
        name = "a_" + name
    return name


def camel(text: str) -> str:
    """`Arith::sum_to?` → `ArithSumTo`."""
    parts = re.split(r"[^A-Za-z0-9]+", text)
    return "".join(p[:1].upper() + p[1:] for p in parts if p)


def contract_name(contract: dict) -> str:
    return camel(contract["owner"]) + camel(contract["method"])


def module_name(name: str) -> str:
    return f"Books.Contracts.Proved.{name}"


def run(cmd: list[str], *, stdin: str | None = None, cwd: str | None = None, timeout: int = 600):
    return subprocess.run(
        cmd, input=stdin, capture_output=True, text=True, cwd=cwd, timeout=timeout, check=False
    )


def _with_file(text: str, fn):
    fd, path = tempfile.mkstemp(suffix=".rb")
    try:
        with os.fdopen(fd, "w") as fh:
            fh.write(text)
        return fn(path)
    finally:
        os.unlink(path)


class Interrupted(Exception):
    """A subprocess was stopped by a signal from outside: its result says nothing
    about the program or the proof."""


def stopped_from_outside(returncode: int) -> bool:
    """Was a process ended by a signal it did not bring on itself? Running out of
    CPU time (SIGXCPU, the limit `limited` sets) is the process's own doing."""
    return returncode < 0 and -returncode != getattr(signal, "SIGXCPU", 24)


def _verdict(p):
    if stopped_from_outside(p.returncode):
        raise Interrupted(f"{p.args[0]} was stopped by signal {-p.returncode}")
    return p


def lean_term(program: str) -> str:
    """The program as a Lean term, as `bin/ruby-lean --lean-term` prints it."""
    p = _verdict(_with_file(program, lambda path: run([RUBY_LEAN, "--lean-term", path])))
    if p.returncode != 0:
        raise ContractError(
            f"the model cannot state this program: {(p.stderr or p.stdout).strip()}"
        )
    return p.stdout.rstrip("\n")


def export_json(program: str) -> str:
    p = _verdict(run([RUBY, EXPORT_JSON], stdin=program))
    if p.returncode != 0:
        raise ContractError(f"the desugarer declines this program: {p.stderr.strip()}")
    return p.stdout


def _literal(leaf_type: str, sentinel: str) -> str:
    """The Lean term of a leaf's sentinel literal, as `bin/ruby-lean --lean-term` prints it."""
    if leaf_type == "Int":
        return f"RubyCore.Expr.int {sentinel}"
    return f"RubyCore.Expr.str {lean_string(sentinel)}"


def abstract(
    term: str,
    sentinels: list,
    names: list[str],
    types: list[str] | None = None,
    required: bool = True,
) -> str:
    """Replace each sentinel literal in `term` with its variable. With
    `required`, every argument must occur."""
    types = types or ["Int"] * len(names)
    for s, name, t in zip(sentinels, names, types, strict=True):
        literal = _literal(t, str(s))
        pattern = re.escape(literal) + (r"\b" if t == "Int" else "")
        replacement = f"RubyCore.Expr.{'int' if t == 'Int' else 'str'} {name}"
        term, n = re.subn(pattern, lambda _m, r=replacement: r, term)
        if n == 0 and required:
            raise ContractError(f"argument `{name}` does not occur in the program's term")
    leftover = [s for s in sentinels if str(s) in term]
    if leftover:
        raise ContractError(f"a sentinel survived abstraction: {leftover[0]}")
    return term


def indent(text: str, by: str = "  ") -> str:
    return "\n".join(by + line if line.strip() else line for line in text.splitlines())


def ruby_comment(text: str) -> str:
    """Ruby source inside a Lean doc comment, with blank runs removed."""
    lines = [ln.rstrip() for ln in text.splitlines()]
    lines = [ln for ln in lines if ln.strip()]
    return "\n".join(lines).replace("-/", "- /")


@dataclass
class Header:
    """A contract stated in Lean."""

    name: str
    params: list[str]
    sentinels: list
    text: str
    contract: dict = field(repr=False)
    types: list[str] | None = None
    # Stated with `denM` (Books/Contracts/Denotation.lean) rather than by programs.
    typed: bool = False

    @property
    def module(self) -> str:
        return module_name(self.name)

    @property
    def binder(self) -> str:
        return binders(self.params, self.types or ["Int"] * len(self.params))

    def apply(self, fn: str) -> str:
        if fn == "call":
            return "call"
        return f"{fn} {' '.join(self.params)}".strip()


def binders(names: list[str], types: list[str]) -> str:
    """`(a b : Int) (s : String)`: consecutive names of one type grouped."""
    groups: list[tuple[str, list[str]]] = []
    for n, t in zip(names, types, strict=True):
        if groups and groups[-1][0] == t:
            groups[-1][1].append(n)
        else:
            groups.append((t, [n]))
    return " ".join(f"({' '.join(ns)} : {t})" for t, ns in groups)


def leaves_of(contract: dict, sentinels: list | None = None) -> list[dict]:
    """The values a contract quantifies over. An extractor output without
    `leaves` has one Integer per parameter."""
    if "leaves" in contract:
        return contract["leaves"]
    return [
        {"name": p, "type": "Int", "sentinel": str(s)}
        for p, s in zip(contract["params"], sentinels or [], strict=False)
    ]


KINDS = ("pre", "post", "setup", "call")


def header(contract: dict, sentinels: list | None = None, typed: bool = False) -> Header:
    """The Lean statement of `contract` (one entry of the extractor's output). A
    contract the extractor can state the typed way without needing to (Integer
    arguments only) is stated that way if `typed`, so the program logic can prove it."""
    t = contract.get("typed")
    if t and (t.get("required", True) or typed):
        return typed_header(contract)
    name = contract_name(contract)
    leaves = leaves_of(contract, sentinels)
    params = [lean_ident(leaf["name"]) for leaf in leaves]
    types = [leaf["type"] for leaf in leaves]
    used = [leaf["sentinel"] for leaf in leaves]
    if len(set(params)) != len(params):
        raise ContractError("two parameters have the same Lean name")
    terms = {}
    jsons = {}
    for kind in KINDS:
        program = contract[f"{kind}_program"]
        terms[kind] = abstract(lean_term(program), used, params, types, required=kind != "call")
        jsons[kind] = export_json(program)

    binder = binders(params, types)
    args = " ".join(params)
    concrete = " ".join(
        f"({s})" if t == "Int" else lean_string(s) for s, t in zip(used, types, strict=True)
    )
    owner = contract["owner"]
    call = (
        f"{owner}.{contract['method']}"
        if contract["kind"] == "singleton"
        else f"{owner}#{contract['method']}"
    )
    sig = ", ".join(
        f"{p}: {t}" for p, t in zip(contract["params"], contract.get("types") or [], strict=False)
    )
    sig = (
        f"params({sig}).returns({contract['returns']})"
        if sig
        else f"returns({contract['returns']})"
    )
    forall = f"∀ {binder}, " if params else ""

    def app(kind: str) -> str:
        return "call" if kind == "call" else f"{kind} {args}".strip()

    def applied(kind: str) -> str:
        return f"{kind} {concrete}" if params and kind != "call" else kind

    guards = "\n".join(f"#guard exports {lean_string(jsons[k])} ({applied(k)})" for k in KINDS)
    arguments = "\n".join(
        f"* `{p}` is `{a}`"
        for p, a in zip(contract["params"], contract.get("arguments") or [], strict=False)
        if p != a
    )
    arguments_para = (
        f"\nThe statement quantifies over the values the arguments are built from:\n\n{arguments}\n"
        if arguments
        else ""
    )
    text = f"""import Books.Contracts.Contract

/-!
# The contract of `{call}`

```ruby
sig {{ {sig} }}
pre  {{ {ruby_comment(contract["pre_source"])} }}
post {{ {ruby_comment(contract["post_source"])} }}
modifies {{ {ruby_comment(contract.get("modifies_source", "[]"))} }}
```

from `{os.path.basename(contract["file"])}`, line {contract["line"]}. Generated by
`bin/prove-contracts`: the statement and the audit are the prover's, and only the
part between them was written to prove it.
{arguments_para}-/
namespace {module_name(name)}
open RubyCore RubyCore.Interp Books Books.Contracts

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The precondition program: the definitions, then the precondition's
    parameters bound to the arguments, then its body.

```ruby
{ruby_comment(contract["pre_program"])}
```
-/
def pre {binder} : Expr :=
{indent(terms["pre"])}

/-- The postcondition program: the definitions, then the call, then the
    postcondition's parameters bound to the arguments and the result, then its
    body (with the sig's return type checked first).

```ruby
{ruby_comment(contract["post_program"])}
```
-/
def post {binder} : Expr :=
{indent(terms["post"])}

/-- The setup program: the definitions, then the receiver, then the `modifies`
    block's parameters bound to the arguments, then its Array.

```ruby
{ruby_comment(contract["setup_program"])}
```
-/
def setup {binder} : Expr :=
{indent(terms["setup"])}

/-- The call, continued from where `setup` ends. It reads the arguments `setup`
    stored, so it is the same term for every argument.

```ruby
{ruby_comment(contract["call_program"])}
```
-/
def call : Expr :=
{indent(terms["call"])}

/-! The terms are the programs: decoded from what the desugarer exports, with the
arguments at the literals the prover chose, they are `pre`, `post`, `setup` and
`call`. -/

{guards}

/-- **The contract.** For all integer arguments, if the precondition program
    terminates normally with a truthy value, so does the postcondition program
    (the call terminates normally, its result has the sig's return type, and the
    postcondition is truthy), and the call changes no object that existed before
    it except those its `modifies` list names. -/
def Statement : Prop :=
  {forall}Accepts ({app("pre")}) → Accepts ({app("post")}) ∧ Modifies ({app("setup")}) ({app("call")})

/-- `Statement` is `Holds` for the programs, with the arguments as one tuple. -/
theorem holds_of_statement (h : Statement) :
    Holds {" ".join(f"(fun ({'_' if k == 'call' or not params else 'a'} : {_tuple_type(types)}) => {_apply_proj(k, len(params))})" for k in KINDS)} :=
  fun {"a" if params else "_"} => h{_projs(len(params))}
"""
    return Header(
        name=name, params=params, sentinels=used, text=text, contract=contract, types=types
    )


# Names a typed statement's header defines or opens, which an argument must not shadow.
TYPED_RESERVED = {
    "rest", "defs", "pre", "post", "call", "preProgram", "postProgram", "callProgram",
    "Statement", "world", "slot", "body", "grow", "bindIn", "finished", "finishes", "proof",
    "argObjects", "StatementIn", "StrongStatement", "statement_of_strong", "statement_of_world",
    "Placements", "Placement", "FirstFree",
} | world.NAMES  # fmt: skip

# How long the definitions may run, in transitions, to build the world.
DEFINITIONS_FUEL = 100000


def typed_header(contract: dict) -> Header:
    """The `denM` statement of a contract with an Array argument or result: for
    every machine of the world (the program's machine, one object per object
    argument, then any objects) and every argument of its `sig` type, `HoldsAt`."""
    t = contract["typed"]
    if t.get("error"):
        raise ContractError(t["error"])
    name = contract_name(contract)
    leaves = contract["leaves"]
    params, types, _, args, placed = typed_params(contract)

    programs = {
        "defs": t["definitions"],
        "preProgram": t["pre_program"],
        "postProgram": t["post_program"],
        "callProgram": t["call_program"],
    }
    terms = {k: lean_term(v) for k, v in programs.items()}
    guards = "\n".join(
        f"#guard exports {lean_string(export_json(v))} {k}" for k, v in programs.items()
    )
    owner = contract["owner"]
    call = f"{owner}.{contract['method']}"
    sig = ", ".join(
        f"{p}: {ty}" for p, ty in zip(contract["params"], contract["types"], strict=True)
    )
    sig = (
        f"params({sig}).returns({contract['returns']})"
        if sig
        else f"returns({contract['returns']})"
    )
    binder = binders([*params, "rest"], [*types, "List RubyCore.Object"])
    onames, otypes = object_params(contract)
    obj_binder = f" {binders(onames, otypes)}" if onames else ""
    obj_apply = "".join(f" {n}" for n in onames)
    world = f"world m₀ (argObjects{obj_apply}) rest"
    forall_in = f"{binders(params, types)} " if params else ""
    intro_names = "".join(f"{p} " for p in params)
    in_args = placement_args(args, "Placements.arg P")
    holds_rest = (
        f"[{', '.join(t['arguments'])}] {t['returns']} call\n"
        f"      {_strings(t['pre_params'])} pre {_strings(t['post_params'])} post"
    )

    def defn(key: str, doc: str) -> str:
        return f"""/-- {doc}

```ruby
{ruby_comment(programs[key])}
```
-/
def {key} : Expr :=
{indent(terms[key])}
"""

    m0 = machine_literal(terms["defs"])
    if m0:
        world_def = f"""/-- The program's machine, once its definitions have run, written out: the machine
    `defs` starts in, with what the definitions changed (`Books/Contracts/MachineTerm.lean`).
    The kernel would otherwise run the definitions again for every theorem that
    mentions the world. -/
def m₀ : Machine :=
{indent(m0)}

/-- `m₀` is the machine the definitions leave. -/
theorem m₀_finished : m₀ = finished {DEFINITIONS_FUEL} defs := by kernel_rfl"""
    else:
        world_def = f"""/-- The program's machine, once its definitions have run. -/
def m₀ : Machine := finished {DEFINITIONS_FUEL} defs"""

    text = f"""import Books.Contracts.Denotation
import Books.Contracts.MachineTerm
import Books.ProgramLogic.ContractProofs

/-!
# The contract of `{call}`

```ruby
sig {{ {sig} }}
pre  {{ {ruby_comment(contract["pre_source"])} }}
post {{ {ruby_comment(contract["post_source"])} }}
```

from `{os.path.basename(contract["file"])}`, line {contract["line"]}. Generated by
`bin/prove-contracts`: the statement and the audit are the prover's, and only the
part between them was written to prove it.

The statement is the type-soundness book's reading of the `sig`
(`Books/Contracts/Denotation.lean`): for every machine of the world, the program's
machine after its definitions, then one object per object argument, then any
objects (`rest`), and for all arguments of the `sig`'s types, `HoldsAt`. The program logic
(`Books/ProgramLogic/`) is imported, to prove it with.{objects_doc(contract)}
-/
namespace {module_name(name)}
open RubyCore RubyCore.Interp Books Books.Contracts Books.Contracts.Denotation
open Checker.Soundness (denM arrElems? isIntV ivarOf denSpineFrom)
open Books.Contracts.MachineTerm (classPayload)
open Books.ProgramLogic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

{defn("defs", "The program's definitions.")}
{defn("preProgram", "The precondition: its parameters bound to `nil`, so that they are locals, then its body.")}
{defn("postProgram", "The postcondition, the same way; its last parameter is the result.")}
{defn("callProgram", "The call, reading its arguments from locals.")}
/-! The terms are the programs: decoded from what the desugarer exports, they are the
four programs above. -/

{guards}

-- The definitions finish, so the world is built from the program's machine.
#guard finishes {DEFINITIONS_FUEL} defs

{world_def}

/-- The precondition's body, without the assignments. -/
def pre : Expr := body {len(t["pre_params"])} preProgram
/-- The postcondition's body. -/
def post : Expr := body {len(t["post_params"])} postProgram
/-- The call. -/
def call : Expr := body {len(contract["params"])} callProgram

/-- The object arguments, in argument order, as the statement places them. -/
abbrev argObjects{obj_binder} : List RubyCore.Object :=
  [{", ".join(placed)}]

/-- **The contract, wherever a family `F` of placements puts the object arguments**
    (`Books/Contracts/Placement.lean`). For every array and integer argument, and
    every placement `P` of the family: if the arguments have the `sig`'s types and
    the precondition accepts, the call returns a value of the return type, and the
    postcondition, run in the machine the call left, accepts. -/
def StatementIn (F : Machine → List RubyCore.Object → Type) [Placements F] : Prop :=
  ∀ {forall_in}(P : F m₀ (argObjects{obj_apply})),
    HoldsAt (Placements.machine P) [{", ".join(in_args)}] {holds_rest}

/-- **The contract**, with the object arguments at the first free ids after the
    program's objects, in argument order, and any objects after them. -/
abbrev Statement : Prop := StatementIn FirstFree

/-- **The contract wherever the object arguments are**: at any fresh, distinct
    ids. It does not hold when the contract depends on the ids themselves, which
    `Object#inspect` writes into a String. -/
abbrev StrongStatement : Prop := StatementIn Placement

/-- The strong statement implies the statement: the first free ids are a placement. -/
theorem statement_of_strong (h : StrongStatement) : Statement :=
  fun {intro_names}P => h {intro_names}(Placements.place P)

/-- `Statement` in the form a proof that runs the programs uses: the machine is
    `world`, the arguments are `slot`s. -/
theorem statement_of_world
    (h : ∀ {binder},
      HoldsAt ({world}) [{", ".join(args)}] {holds_rest.replace(chr(10), chr(10) + "  ")}) :
    Statement :=
  fun {intro_names}P => h {intro_names}P.rest
"""
    text += world_section(contract, text, f"end {module_name(name)}\n", terms)
    return Header(
        name=name, params=params, sentinels=[leaf["sentinel"] for leaf in leaves], text=text,
        contract=contract, types=types, typed=True,
    )  # fmt: skip


def objects_doc(contract: dict) -> str:
    """What the statement says of its object arguments, for the header's docstring."""
    objects = contract["typed"].get("objects") or []
    if not objects:
        return ""
    lines = []
    for o in objects:
        fs = ", ".join(f"`{iv}`: {IMMEDIATE[ty]}" for iv, ty in o["fields"])
        lines.append(
            f"* `{o['param']}`: an ordinary `{o['class']}` whose instance variables are {fs}"
        )
    return (
        "\n\nEach object argument is a new object placed in argument order, of its exact class,\n"
        "with the instance variables the type checker proved its `initialize` sets\n"
        "(`Books/Contracts/CheckedTypes.lean`) holding values of their types:\n\n"
        + "\n".join(lines)
        + "\n\nTwo object arguments are two objects; the prover states a contract this way only\n"
        "when nothing in the program writes an instance variable after `initialize`."
    )


def _typed_ident(name: str) -> str:
    """A statement parameter's Lean name: renamed if the header defines it."""
    x = lean_ident(name)
    return x + "_arg" if x in TYPED_RESERVED else x


def typed_params(contract: dict) -> tuple[list[str], list[str], list[str], list[str], list[str]]:
    """A typed statement's parameters, their Lean types, the array parameters, the
    arguments, and the objects placed in the world. An Integer is a value. An
    object argument is placed in the world, in argument order, and its argument is
    its `slot`: an array as an ordinary Array of its parameter, an instance as an
    ordinary instance of its class whose fields, the ones the type checker proved
    its `initialize` sets (`types.py`), hold one value parameter each."""
    t = contract["typed"]
    kinds = {leaf["name"]: leaf["type"] for leaf in contract["leaves"]}
    objects = {o["index"]: o for o in t.get("objects") or []}
    names: list[str] = []
    for i, p in enumerate(contract["params"]):
        names.extend(objects[i]["leaves"] if i in objects else [p])
    idents = {n: _typed_ident(n) for n in names}
    if len(set(idents.values())) != len(names):
        raise ContractError("two parameters have the same Lean name")
    params, types, arrays, args, placed = [], [], [], [], []
    for i, p in enumerate(contract["params"]):
        if i in objects:
            o = objects[i]
            ivars = [f'("{iv}", {idents[leaf]})'
                     for (iv, _), leaf in zip(o["fields"], o["leaves"], strict=True)]  # fmt: skip
            params.extend(idents[leaf] for leaf in o["leaves"])
            types.extend("Value" for _ in o["leaves"])
            args.append(f"slot m₀ {len(placed)}")
            placed.append(f'instObj (classIdOf m₀ "{o["class"]}") [{", ".join(reversed(ivars))}]')
        elif kinds.get(p) == "IntArray":
            params.append(idents[p])
            types.append("Array Value")
            args.append(f"slot m₀ {len(placed)}")
            arrays.append(idents[p])
            placed.append(f"arrayObj {idents[p]}")
        else:
            params.append(idents[p])
            types.append("Value")
            args.append(idents[p])
    return params, types, arrays, args, placed


def object_params(contract: dict) -> tuple[list[str], list[str]]:
    """The parameters `argObjects` takes, and their types: each object argument's
    contents, in argument order (an instance's fields, an array's elements)."""
    params, types, _, _, _ = typed_params(contract)
    t = contract["typed"]
    objects = {o["index"]: o for o in t.get("objects") or []}
    kinds = {leaf["name"]: leaf["type"] for leaf in contract["leaves"]}
    names, tys, k = [], [], 0
    for i, p in enumerate(contract["params"]):
        n = len(objects[i]["leaves"]) if i in objects else 1
        if i in objects or kinds.get(p) == "IntArray":
            names.extend(params[k : k + n])
            tys.extend(types[k : k + n])
        k += n
    return names, tys


def placement_args(args: list[str], arg: str) -> list[str]:
    """The arguments with each object's `slot m₀ k` as `{arg} k`."""
    return [re.sub(r"^slot m₀ (\d+)$", rf"{arg} \1", a) for a in args]


def world_objects(contract: dict) -> list[world.Obj]:
    """A typed contract's object arguments, as the world's facts name them: each
    one's slot, class, and fields with the statement's parameter for each."""
    t = contract.get("typed") or {}
    if not t.get("objects"):
        return []
    params, _, _, args, _ = typed_params(contract)
    objects = {o["index"]: o for o in t["objects"]}
    out, k = [], 0
    for i in range(len(contract["params"])):
        if i not in objects:
            k += 1
            continue
        o = objects[i]
        names = params[k : k + len(o["leaves"])]
        k += len(o["leaves"])
        fields = [(iv, n) for (iv, _), n in zip(o["fields"], names, strict=True)]
        out.append(world.Obj(int(args[i].split()[-1]), o["class"], fields))
    return out


def placed_objects(contract: dict) -> list[world.Obj]:
    """The object arguments the world's facts are about: all of them, at a placement's
    ids, when no argument is an array, and none otherwise, since the array's facts
    are about the first free id."""
    _, _, arrays, _, _ = typed_params(contract)
    return [] if arrays else world_objects(contract)


def world_section(contract: dict, text: str, end: str, terms: dict[str, str]) -> str:
    """The facts about `m₀` a proof through the program logic needs, checked by the
    kernel (`world.py`); empty if none checks."""
    m0_def = f"def m₀ : Machine := finished {DEFINITIONS_FUEL} defs"
    section = world.generate(contract, text, end, m0_def, terms["defs"],
                             [v for k, v in terms.items() if k != "defs"],
                             lambda t: lean(t, timeout=600), placed_objects(contract))  # fmt: skip
    return "\n" + section if section else ""


def machine_literal(defs: str) -> str | None:
    """The machine `defs` leaves, as a Lean term (`Books/Contracts/MachineTerm.lean`);
    None if it cannot be written out, and the header then computes it."""
    code = f"""import Books.Contracts.MachineTerm
import Books.Contracts.Denotation
open RubyCore Books Books.Contracts.Denotation

def defs : Expr :=
{indent(defs)}

#eval IO.println (Books.Contracts.MachineTerm.machineTerm "(start defs)" (start defs)
  (finished {DEFINITIONS_FUEL} defs))
"""
    rc, out = lean(code, timeout=300)
    out = out.strip()
    if _failed(rc, out) or not out.startswith("{ (start defs) with"):
        return None
    return out


def _strings(xs: list[str]) -> str:
    return "[" + ", ".join(lean_string(x) for x in xs) + "]"


def _projections(n: int) -> list[str]:
    """`a.1`, `a.2.1`, …, `a.2.….2`: the components of an `n`-tuple `a`."""
    if n == 1:
        return ["a"]
    return [f"a{'.2' * i}.1" for i in range(n - 1)] + [f"a{'.2' * (n - 1)}"]


def _tuple_type(types: list[str] | int) -> str:
    if isinstance(types, int):
        types = ["Int"] * types
    return "Unit" if not types else " × ".join(types)


def _apply_proj(fn: str, n: int) -> str:
    return " ".join([fn, *_projections(n)]) if n and fn != "call" else fn


def _projs(n: int) -> str:
    return "".join(f" {p}" for p in _projections(n)) if n else ""


SEPARATOR = "\n/-! ## The proof -/\n\n"


STRONG = re.compile(r"^theorem proof : StrongStatement\b", re.MULTILINE)


def strong(proof: str) -> bool:
    """Whether `proof` proves a typed statement's strong form, `StrongStatement`."""
    return bool(STRONG.search(proof))


def footer(h: Header, audit: str | None = None, proof: str = "") -> str:
    """The acceptance check. With `audit` (the axiom line Lean printed), the file
    is the final one, and the audit is fixed with `#guard_msgs`. Without it, a
    typed statement's check also lists what the proof took from the program logic
    (`#logic_uses`, `Books/ProgramLogic/Usage.lean`). A proof of the strong
    statement is recorded as that, `contract_holds_everywhere`, and the statement
    follows from it."""
    root = f"_root_.{h.module}"
    check = f"#print axioms {root}.contract_holds"
    if audit:
        check = f"/-- info: {audit} -/\n#guard_msgs in\n{check}"
    elif h.typed:
        check += f"\n\n#logic_uses {root}.contract_holds"
    if h.typed and strong(proof):
        holds = (
            f"/-- **It holds wherever its object arguments are.** -/\n"
            f"theorem _root_.{h.module}.contract_holds_everywhere : {root}.StrongStatement :=\n"
            f"  {root}.proof\n\n"
            f"/-- **`{h.contract['owner']}.{h.contract['method']}` meets its contract.** -/\n"
            f"theorem _root_.{h.module}.contract_holds : {root}.Statement :=\n"
            f"  {root}.statement_of_strong {root}.proof"
        )
    else:
        holds = (
            f"/-- **`{h.contract['owner']}.{h.contract['method']}` meets its contract.** -/\n"
            f"theorem _root_.{h.module}.contract_holds : {root}.Statement := {root}.proof"
        )
    return f"""
/-! ## The check -/

{holds}

{check}

end {h.module}
"""


def forbidden(proof: str) -> list[str]:
    return [
        w
        for w in FORBIDDEN
        if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(w)}(?![A-Za-z0-9_'])", proof)
    ] + [
        w
        for w in CODE_EXECUTION
        if re.search(rf"(?<![A-Za-z0-9_]){re.escape(w)}(?![A-Za-z0-9_'])", proof)
    ]


@dataclass
class Outcome:
    ok: bool
    messages: str
    audit: str | None = None
    # The program logic's theorems the proof used, without `Books.ProgramLogic.`;
    # None when the statement is not typed, so the check did not ask.
    uses: list[str] | None = None


class Cancelled(Exception):
    """The work this thread was doing was cancelled."""


_local = threading.local()

# Lean runs at most this many at once in this process, whatever asks for them.
_lean_slots = threading.BoundedSemaphore(int(os.environ.get("CONTRACTS_LEAN_JOBS", "2")))


def set_lean_slots(n: int) -> None:
    global _lean_slots
    _lean_slots = threading.BoundedSemaphore(max(1, n))


@contextlib.contextmanager
def cancellation(event: threading.Event | None):
    """Lean runs on this thread stop, and raise `Cancelled`, once `event` is set."""
    old = getattr(_local, "cancel", None)
    _local.cancel = event
    try:
        yield
    finally:
        _local.cancel = old


def cancel_event() -> threading.Event | None:
    """This thread's cancel event, to hand to work it starts on other threads."""
    return getattr(_local, "cancel", None)


def cancelled() -> bool:
    event = getattr(_local, "cancel", None)
    return bool(event and event.is_set())


def limited(cmd: list[str], cpu_seconds: int) -> list[str]:
    """`cmd`, run by a shell that first limits its CPU time."""
    if os.name != "posix":
        return cmd
    return ["/bin/sh", "-c", 'ulimit -t "$0" && exec "$@"', str(cpu_seconds), *cmd]


def lean(file_text: str, timeout: int = 900, module: str | None = None) -> tuple[int, str]:
    """Elaborate a Lean file with the books package on the path, and the compiled
    headers (`HEADERS`) too. With `module` (`ContractHeaders.K…`), the file is
    compiled as that module into `HEADERS`, for later files to import. The run is
    limited in wall-clock and CPU time, waits for a free Lean slot, and stops when
    this thread's work is cancelled."""
    if cancelled():
        raise Cancelled
    if module:
        # Lean names a module by its path under the root, so the source goes there.
        path = module_file(module, ".lean")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        args = ["--root=" + HEADERS, "-o", module_file(module, ".olean.tmp"), path]
    else:
        fd, path = tempfile.mkstemp(suffix=".lean")
        os.close(fd)
        args = [path]
    try:
        with open(path, "w") as fh:
            fh.write(file_text)
        slots = _lean_slots
        while not slots.acquire(timeout=0.5):
            if cancelled():
                raise Cancelled
        try:
            env = dict(os.environ, LEAN_PATH=HEADERS)
            p = subprocess.Popen(
                limited(["lake", "env", "lean", *args], timeout + 60),
                cwd=BOOKS,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                env=env,
            )
            out = _wait(p, timeout)
        finally:
            slots.release()
        if out is None:
            return 124, f"Lean did not finish within {timeout} s"
        if stopped_from_outside(p.returncode):
            raise Interrupted(f"Lean was stopped by signal {-p.returncode}")
        if p.returncode < 0:
            return p.returncode, out + f"\nLean ran out of CPU time ({timeout + 60} s)"
        return p.returncode, out.replace(path, "Proof.lean")
    finally:
        os.unlink(path)


def _wait(p: subprocess.Popen, timeout: int) -> str | None:
    """`p`'s output once it exits; None if it ran out of time. Kills it, and
    raises `Cancelled`, if this thread's work is cancelled meanwhile."""
    waited = 0.0
    while True:
        try:
            out, _ = p.communicate(timeout=0.5)
            return out
        except subprocess.TimeoutExpired:
            waited += 0.5
            if cancelled() or waited >= timeout:
                p.kill()
                p.communicate()
                if cancelled():
                    raise Cancelled from None
                return None


# Compiled headers, and the declarations an agent chose to keep, as Lean modules
# that later files import, so that neither is elaborated again. A module's name
# is a hash of its text and of the compiled books it imports, so a changed
# header or a rebuilt book gets a new one.
HEADERS = os.path.join(BOOKS, ".lake", "contract-headers")

# The books' compiled modules a header imports, directly or not, under
# `.lake/build/lib/lean/Books`. A module that imports others is rebuilt when they
# change, so the program logic is covered by the one module headers import.
HEADER_IMPORTS = (
    "Contracts/Contract", "Contracts/Denotation", "Contracts/MachineTerm", "Contracts/Explore",
    "ProgramLogic/ContractProofs",
)  # fmt: skip

# Compiled modules not used for this long are removed.
HEADER_DAYS = 14

_build_guard = threading.Lock()
_build_locks: dict[str, threading.Lock] = {}


def module_file(module: str, suffix: str) -> str:
    return os.path.join(HEADERS, *module.split(".")) + suffix


def _fingerprint() -> str:
    """When the compiled books a header imports were built."""
    lib = os.path.join(BOOKS, ".lake", "build", "lib", "lean", "Books")
    parts = []
    for name in HEADER_IMPORTS:
        try:
            st = os.stat(os.path.join(lib, *name.split("/")) + ".olean")
            parts.append(f"{name}:{st.st_size}:{st.st_mtime_ns}")
        except OSError:
            parts.append(f"{name}:missing")
    return ";".join(parts)


def _digest(*texts: str) -> str:
    return hashlib.sha256("\0".join(texts).encode()).hexdigest()[:24]


def _failed(rc: int, out: str) -> bool:
    return rc != 0 or bool(re.search(r":\d+:\d+: error", out))


def _prune() -> None:
    folder = os.path.join(HEADERS, "ContractHeaders")
    cutoff = time.time() - HEADER_DAYS * 86400
    with contextlib.suppress(OSError):
        for name in os.listdir(folder):
            path = os.path.join(folder, name)
            with contextlib.suppress(OSError):
                if os.stat(path).st_mtime < cutoff:
                    os.unlink(path)


def compiled(module: str, text: str, timeout: int = 900) -> tuple[bool, str]:
    """Compile `text` as `module` unless it already is; whether it compiled, and
    Lean's messages."""
    with _build_guard:
        lock = _build_locks.setdefault(module, threading.Lock())
    with lock:
        olean = module_file(module, ".olean")
        if os.path.exists(olean):
            os.utime(olean)
            return True, ""
        rc, out = lean(text, timeout, module=module)
        tmp = module_file(module, ".olean.tmp")
        if not _failed(rc, out) and "declaration uses 'sorry'" not in out and os.path.exists(tmp):
            os.replace(tmp, olean)
            return True, out
        with contextlib.suppress(OSError):
            os.unlink(tmp)
        return False, out


def preamble(h: Header) -> str:
    """The header's namespace, `open`s and options: what a file that imports the
    compiled header starts with, to be in the same place."""
    lines = h.text.splitlines()
    start = next((i for i, ln in enumerate(lines) if ln.startswith("namespace ")), len(lines))
    out = []
    for ln in lines[start:]:
        if ln.startswith(("/--", "def ", "/-!")):
            break
        out.append(ln)
    return "\n".join(out).strip()


class Session:
    """One agent's Lean: the header compiled once, and each block of declarations
    the agent kept compiled after it, so that a run elaborates only its own text.
    Only `check` accepts a proof, and it does so by checking the whole file."""

    def __init__(self, h: Header):
        self.h = h
        self.kept: list[str] = []
        self._layer: str | None = None
        self._header: tuple[str | None, str] | None = None

    def header_module(self) -> tuple[str | None, str]:
        """The compiled header's module, or None and why it did not compile."""
        if self._header is None:
            _prune()
            name = "ContractHeaders.H" + _digest(_fingerprint(), self.h.text)
            ok, out = compiled(name, self.h.text + f"\nend {self.h.module}\n")
            self._header = (name if ok else None, out)
        return self._header

    def base(self) -> str | None:
        return self._layer or self.header_module()[0]

    def _file(self, base: str, code: str, close: bool = True) -> str:
        end = f"\n\nend {self.h.module}\n" if close else "\n"
        return f"import {base}\n\n{preamble(self.h)}\n\n{code}{end}"

    def kept_text(self) -> str:
        return "\n\n".join(self.kept)

    def run(self, code: str, keep: bool = False, timeout: int = 600) -> str:
        """Lean's messages for `code` after the header and what was kept. With
        `keep`, `code` is kept for the runs after it if it checks."""
        bad = [w for w in forbidden(code) if keep or w not in ("sorry", "admit")]
        if bad:
            return f"refused: the code may not contain: {', '.join(bad)}"
        base = self.base()
        if base is None:
            if keep:
                return "not kept: the header did not compile:\n" + self.header_module()[1][-3000:]
            text = self.h.text + "\n" + self.kept_text() + "\n" + code
            rc, out = lean(text + f"\n\nend {self.h.module}\n", timeout)
            return out.strip() or f"(no messages; lean exited with status {rc})"
        if keep:
            name = "ContractHeaders.K" + _digest(base, code)
            ok, out = compiled(name, self._file(base, code), timeout)
            if not ok:
                return (
                    out.strip() or "(no messages)"
                ) + "\n\nNOT KEPT: fix the errors and send it again."
            self.kept.append(code)
            self._layer = name
            return (out.strip() or "(no messages)") + (
                f"\n\nKEPT: block {len(self.kept)}; later runs and check_proof see its declarations."
            )
        rc, out = lean(self._file(base, code), timeout)
        return out.strip() or f"(no messages; lean exited with status {rc})"

    def check(self, proof: str, timeout: int = 900) -> tuple[Outcome, str]:
        """Is `proof`, after the kept declarations, a proof of the contract? The
        outcome, and the whole proof text it was decided for."""
        whole = (self.kept_text() + "\n\n" + proof) if self.kept else proof
        bad = forbidden(proof)
        if bad:
            return Outcome(False, f"the proof may not contain: {', '.join(bad)}"), whole
        base = self.base()
        if base is not None:
            # A quick check against the compiled modules first: most proofs that fail
            # fail here, without the header and the kept blocks run again.
            rc, out = lean(
                self._file(base, proof + "\n" + footer(self.h, proof=whole), close=False), timeout
            )
            if _failed(rc, out):
                return Outcome(False, out or f"lean exited with status {rc}"), whole
        outcome = check(self.h, whole, timeout)
        if not outcome.ok and base is not None and self.kept:
            outcome.messages = (
                "The proof checks after the kept blocks, but not as one file (the kept "
                "blocks, then the proof), which is what is recorded:\n" + outcome.messages
            )
        return outcome, whole


def axiom_line(h: Header, output: str) -> str | None:
    m = re.search(
        rf"'{re.escape(h.module)}\.contract_holds' depends on axioms: \[([^\]]*)\]", output
    )
    if m is None:
        if f"'{h.module}.contract_holds' does not depend on any axioms" in output:
            return f"'{h.module}.contract_holds' does not depend on any axioms"
        return None
    return m.group(0)


LOGIC = "Books.ProgramLogic."


def logic_uses(output: str) -> list[str] | None:
    """What `#logic_uses` printed: the program logic's theorems a proof used."""
    m = re.search(r"program logic uses: \[([^\]]*)\]", output)
    if m is None:
        return None
    names = [n.strip() for n in m.group(1).split(",") if n.strip()]
    return [n.removeprefix(LOGIC) for n in names]


def check(h: Header, proof: str, timeout: int = 900) -> Outcome:
    """Is `proof` a proof of the contract? Only this decides."""
    bad = forbidden(proof)
    if bad:
        return Outcome(False, f"the proof may not contain: {', '.join(bad)}")
    rc, out = lean(h.text + SEPARATOR + proof + "\n" + footer(h, proof=proof), timeout)
    audit = axiom_line(h, out)
    if rc != 0 or re.search(r":\d+:\d+: error", out):
        return Outcome(False, out or f"lean exited with status {rc}")
    if "declaration uses 'sorry'" in out:
        return Outcome(False, out)
    if audit is None:
        return Outcome(False, out + "\n(the axiom audit of contract_holds did not run)")
    axioms = set()
    if "depends on axioms" in audit:
        axioms = {a.strip() for a in audit.split("[", 1)[1].rstrip("]").split(",") if a.strip()}
    extra = axioms - STANDARD_AXIOMS
    if extra:
        return Outcome(False, f"the proof depends on non-standard axioms: {sorted(extra)}")
    return Outcome(True, out, audit, logic_uses(out))


def explore(h: Header, code: str, timeout: int = 600) -> str:
    """Run Lean commands after the header, for the agent to look around."""
    return Session(h).run(code, timeout=timeout)


def final_file(h: Header, proof: str, audit: str) -> str:
    return h.text + SEPARATOR + proof.rstrip() + "\n" + footer(h, audit, proof)


def dump(obj) -> str:
    return json.dumps(obj, indent=2)
