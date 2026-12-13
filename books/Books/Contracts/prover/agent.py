"""The proof agent: Claude, with Lean, looking for a proof of one contract.

The loop is the Messages API's tool loop, run here, because every tool needs
this checkout and its Lean build. The agent is untrusted: it proposes Lean text,
and only `lean.check` (the Lean kernel, the prover's own header and footer, and
the axiom audit) decides whether a proof is accepted.

Credentials come from the environment the way the Anthropic SDK finds them
(`ANTHROPIC_API_KEY`, or a profile from `ant auth login`); nothing here reads or
stores them.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass, field

from . import lean, logic
from .paths import BOOKS, CONTRACTS, ROOT

MODEL = "claude-opus-5-5"
EFFORT = "high"
MAX_TOKENS = 64000
FALLBACK_BETA = "server-side-fallback-2026-07-01"
TOOL_OUTPUT_LIMIT = 8000

READABLE = (".lean", ".md", ".rb")
READ_ROOTS = ("books/Books", "ruby-lean/RubyCore", "docs")

TOOLS = [
    {
        "name": "run_lean",
        "description": (
            "Elaborate Lean commands after the contract's header (inside its namespace, with "
            "`pre`, `post` and `Statement` in scope) and after every block kept so far, and "
            "return Lean's messages. Use it to look around "
            "(`#kernel_steps 3000 (fun (x : Int) => start (post x))`, `#kernel_whnf …`, "
            "`#contract_trace 300 (start (post 3))`) and to try lemmas. The header is compiled "
            "once, so a run costs only its own commands. With `keep: true`, code that checks "
            "(no errors, no `sorry`) is kept: later runs and `check_proof` see its declarations "
            "without checking them again. Keep each lemma once it checks."
        ),
        "eager_input_streaming": True,
        "input_schema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Lean commands"},
                "keep": {
                    "type": "boolean",
                    "description": "Keep the declarations for later calls if the code checks",
                },
            },
            "required": ["code"],
        },
    },
    {
        "name": "check_proof",
        "description": (
            "Submit a proof: Lean text, placed after the header and the kept blocks, that "
            "defines `theorem proof : Statement` (or, for a typed statement, `StrongStatement`). "
            "Send only what is not kept already; the "
            "recorded proof is the kept blocks followed by this text. The prover appends its own check "
            "(`contract_holds : Statement := proof` and an axiom audit) and elaborates the file. "
            "Returns `ACCEPTED` or Lean's messages. Only this accepts a proof."
        ),
        "eager_input_streaming": True,
        "input_schema": {
            "type": "object",
            "properties": {
                "proof": {"type": "string", "description": "Lean text defining `proof`"}
            },
            "required": ["proof"],
        },
    },
    {
        "name": "read_file",
        "description": (
            "Read a file of the repository (under books/Books, ruby-lean/RubyCore or docs; "
            ".lean, .md or .rb), with line numbers."
        ),
        "eager_input_streaming": True,
        "input_schema": {
            "type": "object",
            "properties": {
                "path": {"type": "string", "description": "Path relative to the repository root"},
                "offset": {"type": "integer", "description": "First line, from 1"},
                "limit": {"type": "integer", "description": "Number of lines"},
            },
            "required": ["path"],
        },
    },
    {
        "name": "search",
        "description": (
            "Search the repository's Lean and Ruby sources (under books/Books, ruby-lean/RubyCore "
            "or docs) for a regular expression; returns matching lines with file and line number."
        ),
        "eager_input_streaming": True,
        "input_schema": {
            "type": "object",
            "properties": {
                "pattern": {"type": "string", "description": "An extended regular expression"},
                "path": {
                    "type": "string",
                    "description": "Directory or file to search, default books/Books",
                },
            },
            "required": ["pattern"],
        },
    },
]

INSTRUCTIONS = """\
You prove contracts on Ruby methods in Lean, against an executable model of Ruby
(the `RubyCore` machine and its step function `stepFn`).

## The task

A contract is a `pre`, a `post` and a `modifies` block (each optional) on a method
with a Sorbet `sig`. The prover has turned it into a Lean file whose header defines

  * `pre a₁ … aₙ : Expr`  — the program that loads the method's definitions, binds
    the precondition's parameters to the arguments, and evaluates it;
  * `post a₁ … aₙ : Expr` — the program that loads the definitions, calls the method
    on the arguments, binds the postcondition's parameters to the arguments and the
    result, and evaluates `result.is_a?(<return type>) && (<postcondition>)`;
  * `setup a₁ … aₙ : Expr` — the program that loads the definitions, stores the
    receiver in `$contract_recv__`, and ends with the `modifies` Array (`[]` when
    the method has none);
  * `call : Expr` — the call `$contract_recv__.m($contract_arg_0__, …)` alone,
    reading the arguments `setup` stored in globals;

`a₁ … aₙ` are the values the arguments are built from: an `Int` for an Integer
argument, a `String` for a String argument (written as a string literal), and,
for an instance of a class the program defines, the values its `initialize`
takes (`Point.new(p_x, p_y)` gives `p_x p_y : Int`). The header's doc comment
lists how each argument is built. Each program builds an argument once and
passes that object around, so the postcondition sees what the method saw.
  * `Statement : Prop := ∀ a₁ … aₙ, Accepts (pre …) → Accepts (post …) ∧ Modifies (setup …) (call …)`.

`Accepts p` means: `p`, started the way `rubycore` starts it (`start p`, on the
booted core library), terminates normally with a truthy value. So the statement
is total correctness: from any arguments the precondition accepts, the call
terminates without raising and the postcondition holds. `Modifies setup call`
is the frame: `setup` runs to `m₀`, `call` continued from `m₀` (`resume m₀ call`)
returns in `m₁`, and every object of `m₀` outside the `modifies` list is
unchanged in `m₁`.

Your job is Lean text that defines `theorem proof : Statement`. Submit it with
`check_proof`. The prover then appends `contract_holds : Statement := proof`
and `#print axioms`, and accepts the proof only if Lean elaborates the file with
no error and the axioms are among `propext`, `Classical.choice`, `Quot.sound`.
The proof may not contain `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `unsafe`, `#exit`, `debug.skipKernelTC`, or define
syntax, macros or elaborators; neither it nor `run_lean` code may mention `#eval`,
`run_tac` and the like, `IO`, or the `Lean` namespace, since those can run
programs. To watch a concrete run, use `#contract_trace k m`. You may define your own lemmas and definitions,
but do not reuse the header's names (`pre`, `post`, `Statement`, `StrongStatement`,
`holds_of_statement`) or `contract_holds`.

If the contract is false, do not try to prove it: say so, with the arguments
that break it and why, and stop. The prover has already run both programs on
sample inputs under CRuby and the model, and its findings are in the first
message.

## How proofs here work

The Lean kernel can evaluate `stepFn` on a machine whose integer inputs are
variables. So a straight-line stretch of execution is proved by asking it to
run: `stepN k m = some m'` by `kernel_rfl`. It stops where the machine branches
on a value it cannot decide (`a > b` for variables `a`, `b`).

  1. `#kernel_steps K (fun (a b : Int) => start (post a b))` says how many
     transitions run before the kernel gets stuck, and what it is stuck on.
     `#kernel_whnf (fun (a b : Int) => (after k (start (post a b))).ctl)` shows
     the value being tested; `....kont.head?` shows what will act on it.
  2. At a test, state its value and continue from each outcome:
       theorem s0 (a b : Int) :
           stepN 43 (start (post a b)) =
             some ((after 43 (start (post a b))).test (compare a b == .gt)) := by kernel_rfl
     then run on from `(after 43 (start (post a b))).test true` and `.test false`.
     The value must be definitionally equal to what the builtin computes; the
     table in `Contract.lean` gives the builtins' forms. A value that is a local
     variable computed earlier is the arithmetic that computed it (`a - b`).
  3. At the end: `stepN k m = some (after k m)` by `kernel_rfl`,
     `stepFn (after k m) = .done (outcome (after k m)).1 (outcome (after k m)).2`
     by `kernel_rfl`, and `(outcome (after k m)).1 = .bool (…)` by `kernel_rfl`.
     `Accepts.of_outcome` assembles a run with a truthy value.
  4. In the proof, decide each test from the hypotheses: `cmp_gt`, `cmp_lt`,
     `cmp_ne_lt`, `cmp_ne_gt`, `beq_int` turn the builtin forms into `decide`
     propositions, then `simp`/`omega`. Strings: `+` is `++` and `length` is
     `.int ↑s.length`, so `String.length_append`, `push_cast`, then `omega`. An
     object's accessors read back the variables it was built from. `stepN_test` replaces a test's value by
     `true` or `false`; `stepN_add` chains segments.
  5. The precondition: run `start (pre …)` the same way to its value `v` and
     use `Accepts.iff_of_runs (Runs.of_outcome …)` to turn the hypothesis
     `Accepts (pre …)` into `Truthy v`, then `truthy_bool` and the `cmp_*`
     lemmas into arithmetic. If `pre` itself branches, a branch that ends falsy
     contradicts the hypothesis (`Accepts.false_of_runs`). For `n >= 0`:

         theorem pre_iff (n : Int) : Accepts (pre n) ↔ 0 ≤ n := by
           rw [Accepts.iff_of_runs (Runs.of_outcome (pre_run n) (pre_done n)),
             pre_value, truthy_bool, cmp_ne_lt, decide_eq_true_eq]

     where `pre_run` is `stepN 35 … = some (after 35 …)` by `kernel_rfl`,
     `pre_done` is `stepFn (after 35 …) = .done (outcome …).1 (outcome …).2`,
     and `pre_value` is `(outcome …).1 = .bool (compare n 0 != .lt)`.
  6. The frame. Run `start (setup …)` to its end like any program (it has no
     branches unless the `modifies` block does): `s0 : stepN k (start (setup …)) =
     some (after k …)` and its `.done`. Let `C0 := (outcome (after k …)).2`. Run
     `resume C0 (call …)` the same way, splitting at the call's tests as in
     step 2. In each branch, finish with

         Modifies.intro (Runs.of_outcome s0 s0_done)
           (returns_of_outcome r r_done) (Unchanged.of_view v)

     where `v : oldView FP C0.heap.objs.size m₁ = oldView FP C0.heap.objs.size C0`
     with `FP := footprint C0 (outcome (after k …)).1`, proved by `kernel_rfl`.
     If `kernel_rfl` refuses `v`, the call writes an object the list does not
     name: say so rather than trying further. The worked proof below ends with a
     frame.
  7. A loop: the inductive-invariant method. Choose the loop head as a cut
     point, write the machine there as a function of the loop variables (see
     `loopHead` in `Books/FastPower/Fast/Proof.lean`: the frame that holds the
     method's locals is updated with `set!`; `#contract_trace 400 (start (post 3))`
     shows frame numbers and locals on a concrete run), prove one segment per
     path between cut points, and conclude with `Preserved.returns` /
     `Accepts.of_preserved` from `Contract.lean`, whose measure only has to
     decrease (no exact step counts needed).

Work in small checked steps: state a few segment theorems, run them with
`run_lean`, and fix what fails, before writing the final assembly. Keep each
block once it checks (`keep: true`), so that later runs and `check_proof` build
on it without checking it again, and submit only the assembly. `abbrev` names
for the machines keep statements short. `set_option maxRecDepth` and `maxHeartbeats` are already set.
Prove `post` and the frame as two theorems and combine them:
`theorem proof : Statement := fun a b _ => ⟨post_ok a b, frame a b⟩`. (A
contract with an Array argument or result has no frame; see its section below.)
When `check_proof` answers `ACCEPTED` you are done.

## Contract.lean (the library; already imported)

```lean
{contract}
```

## Books/Lib/Exec.lean and Books/Lib/Invariant.lean (also imported)

```lean
{exec}
```

```lean
{invariant}
```

## A worked contract proof

The contract of `Distance#between` (no precondition):

```ruby
sig {{ params(a: Integer, b: Integer).returns(Integer) }}
post {{ |a, b, d| d >= 0 && (d == a - b || d == b - a) }}
def between(a, b)
  a > b ? a - b : b - a
end
```

The accepted proof:

```lean
{between}
```

## Contracts with an Array argument or result

A contract whose `sig` has a `T::Array[Integer]` argument or result is stated
differently: its header imports `Books.Contracts.Denotation`, and states the
contract once, `StatementIn F`, for a family `F` of placements of the object
arguments (`Books/Contracts/Placement.lean`): `∀ (xs : Array Value) (x : Value) …
(P : F m₀ (argObjects …)), HoldsAt (Placements.machine P) [Placements.arg P 0, x, …] …`.
`Statement` is `StatementIn FirstFree`, the arguments at the first free ids, and
`StrongStatement` is `StatementIn Placement`, the arguments at any fresh,
distinct ids; `statement_of_strong` gives the first from the second. Prove
either: `theorem proof : Statement`, or `theorem proof : StrongStatement` when the
proof never needs to know an id, which a proof through the program logic does
not. To prove `Statement` by running, start from `statement_of_world`, which
states it with the machine `world m₀ (argObjects …) rest` and the arguments
`slot m₀ i`. The arguments are values in a machine of the contract's world, not
built by a program, and the postcondition runs in the machine the call left. The
library:

```lean
{denotation}
```

The way to prove one:

* `theorem proof : Statement := statement_of_world <| by`, then `rintro` the
  arguments, `rest`, the `Typed` hypothesis (`⟨hxs, hx, -⟩`) and the
  precondition's acceptance.
* `obtain ⟨ns, rfl⟩ := den_int_array m₀ xs rest hxs` turns an array argument into
  `(ns.map Value.int).toArray` with `ns : List Int`; for an Integer argument
  `cases x <;> simp_all [denM, Checker.Soundness.isIntV]` gives `.int n`. After
  that the kernel evaluates with `ns`, `n` and `rest` unknown. (`den_int_array` is
  for the first array argument; for a later one, unfold `denM` and use
  `world_slot` and `ints_of_den`.)
* The call: `returns_of_outcome` with `kernel_rfl` step theorems, as below. The
  return type: `den_int` for an Integer; `den_of_ints` with a `kernel_rfl` lemma
  giving `arrElems?` of the result for an Array.
* Where the kernel stops because a value depends on an array's unknown length
  (its last element, its size compared with a number), prove what the value is and
  carry on with `returns_of_value`. The first-look surveys run on one concrete
  sample, so the symbolic runs may stop sooner than they say.
* Anything that walks the whole array (a loop, `each`, `sort`) needs induction on
  `ns`; the kernel cannot run it for an unknown list.
* A union or nilable return type: `rw [den_union]` (or `den_nilable`) before
  `left`/`right`; `denM` does not unfold by itself.
* An object the method creates (a String literal it returns, a new Array) sits at
  an id past `rest`, which the kernel cannot compute. State the result as
  `.ref (h.alloc o).1` and the heap as `(h.alloc o).2` by `kernel_rfl`, with `h`
  the heap just before the allocation, then use `get_alloc` or `isAName_alloc`
  (for `.cls`), and finish with `kernel_rfl`.
* `a == a` on an Array argument: when the run stops at `Builtins.run "Array#=="`,
  `array_eq_self` gives the result; its hypothesis, the array's payload, is a
  `kernel_rfl` lemma.

`Books/Contracts/DenotationExamples.lean` proves three such contracts. The proof
accepted for

```ruby
sig {{ params(arr: T::Array[Integer], x: Integer).returns(T::Array[Integer]) }}
post {{ |a, x, r| r.equal?(a) && a.last == x }}
def self.add(arr, x)
  arr.push(x)
end
```

is

```lean
{add}
```

## Typed contracts through the program logic

A typed header also imports `Books.ProgramLogic.ContractProofs` and opens
`Books.ProgramLogic`: a Hoare logic over the model's `Expr`
(`Books/ProgramLogic/README.md`). A proof in it follows the program's syntax, one
rule per construct, and each rule is proved sound once, so the proof does not run
the machine except for a few facts about `m₀`. It needs no step counts, and it
checks faster than a proof by running: `Lists.add`'s file checks in 4 s against
10 s, of which the header takes 2. Use it where it reaches, and run the machine where it does not; the
two mix, since a fact the logic needs can be proved by running.

`Triple W P e Q`: from a machine where the world invariant `W` and `P` hold,
evaluating `e` returns a value `v` and leaves a machine where `W` and `Q v` hold,
with the same frame stack. `Derivable registry W P e Q` is a derivation from the
registry's rules; `.sound` turns it into the triple. `derive_triple` builds the
derivation from the program and leaves one goal, the verification condition: that
the precondition gives what the program needs. The way to prove a contract:

1. **The world, already in the header.** Its section "The world's facts",
   generated from the programs and checked by the kernel, gives the world
   invariant `W := HeapWorld m₀.heap` (`m₀`'s objects, then any others) and what
   the rules need of it: `ownerV`, the method's owner, and `owner_const`, the
   constant naming it; `methBody`, the method's body, and `method_entry`, that
   calling it enters the body; `rootClean_world`; an `IntBinop` fact for each
   Integer operator the programs use (`int_lt`, `int_add`, …); and, for the first
   array argument (`slot m₀ 0`, whose elements `ArrAtIn m₀.heap xs` gives), a
   `Spec` for each Array method the programs call (`push_spec`, `last_spec`,
   `size_spec`, `equal_spec`, …). Do not redefine these names. A fact the header
   lacks, you prove the same way: every fact that makes the kernel evaluate `m₀`
   in one theorem, since it reduces `m₀` again, about 1.5 s, in each declaration
   that needs it, and the logic's forms from it by lemmas proved for any heap
   (`TopConst.of_grownHeap`, `MethodEntry.of_frame`, `IntBinop.of_grownHeap`,
   `push_spec_of`, `reader_spec_of`, `self_arg_spec_of`). Do not make the kernel
   compare a closed term that mentions `m₀` (`m₀.heap.objs.size` with
   `slot m₀ 0`, say): use the lemmas stated with `slot` (`arrElems_slot`).

   With object arguments and no array, the header says in its docstring which
   fields each has, and its world section gives `ObjWorld P`, the world with the
   objects at the ids of a placement `P : Placement m₀ (argObjects v₁ … vₙ)`: take
   it as your invariant, for any `P`, and prove `StrongStatement`, with
   `PlacedWorld.of_placement P` for the bridge. A fact of `W` carries over by
   `objWorld_sub P` (`IntBinop.mono`, `TopConst.mono`, `MethodEntry.mono`).
   `reader_x P` specifies a field reader `x` on every object argument with it:
   its ghost is the caller's locals, which it keeps (`LocalsAt`), and the answer,
   the field of whichever argument the receiver is (`P.arg i`). `logic_vc`, after `derive_triple`, does the routine part of a
   verification condition: parameter reads, calls with such specifications,
   operands, and an Integer identity at the end; it returns what it cannot close.
   The arguments' types, from `Typed`, are facts about their fields:
   `P.ivarOf_arg` reads one.
2. **The program's methods.** A method the call reaches gets a `Spec` from a
   derivation of its body, by `spec_of_body` (`Books/ProgramLogic/Method.lean`),
   or `spec_of_body_self`, whose body also knows `self` and `LocalsAt` of its
   parameters.
3. **The contract's three programs.** For each: `simp only [pre, preProgram, body,
   List.drop]` (and the same for `call` and `post`) to expose the expression, put
   the facts in the context (`have := push_spec`), then `derive_triple` (`using
   HeapWorld.setLocal` when the program binds a local), and prove what is left.
   A builtin's specification that changes nothing takes the caller's frames as
   its ghost, so its postcondition says they are unchanged; `getLocal_of_frames`
   then reads the caller's locals after the call.
4. **The bridge.** `holdsAt_of_triples` (`Books/ProgramLogic/Contract.lean`) gives
   `HoldsAt` from the three triples; `holdsAt_of_triples_locals` gives each
   program `LocalsAt` of its parameters too.

Not covered yet: loops, blocks, Strings, writing an instance variable, methods of
objects other than field readers, calls without a receiver, and methods with parameters other than required
positional ones. For those, run the machine as above, or prove the `Spec` or
world fact the logic needs by running and use it in a derivation. If you prove a
general lemma that would make a good rule, say so in your last message.

{logic_index}

The proof of `Lists.add`'s contract through the logic, accepted with the header
`bin/prove-contracts` writes for it:

```lean
{add_logic}
```

The proof of `Plane.dot(p, q)`, two `Point`s, `post {{ |p, q, r| r == (q.x * p.x) +
(q.y * p.y) }}`, which the prover writes itself (`prover/skeleton.py`); when it cannot
complete one, you are given its attempt to finish:

```lean
{dot_logic}
```

## A worked loop proof (not in contract form)

`Books/FastPower/Fast/Proof.lean` proves a squaring loop correct with an
inductive invariant; `Inductive`/`Advance` there are the exact-count version of
`Preserved`/`Progress`.

```lean
{fast}
```
"""


def _read(rel: str) -> str:
    with open(os.path.join(ROOT, rel)) as fh:
        return fh.read()


def system_prompt() -> str:
    """Stable across contracts and runs, so it is cached."""
    return INSTRUCTIONS.format(
        contract=_read("books/Books/Contracts/Contract.lean"),
        exec=_read("books/Books/Lib/Exec.lean"),
        invariant=_read("books/Books/Lib/Invariant.lean"),
        between=_read("books/Books/Contracts/prover/examples/between.proof"),
        fast=_read("books/Books/FastPower/Fast/Proof.lean"),
        denotation=_read("books/Books/Contracts/Denotation.lean"),
        add=_read("books/Books/Contracts/prover/examples/add.proof"),
        add_logic=_read("books/Books/Contracts/prover/examples/add_logic.proof"),
        dot_logic=_read("books/Books/Contracts/prover/examples/dot_logic.proof"),
        logic_index=logic.index(),
    )


def first_message(h: lean.Header, sources: dict[str, str], findings: str, explored: str = "",
                  standard=None) -> str:  # fmt: skip
    """The task. With `standard`, a `skeleton.Skeleton` and Lean's messages on it, the
    agent is asked to complete the prover's proof rather than write one."""
    c = h.contract
    hints = "\n".join(f"  line {i['line']}: invariant {{ {i['source']} }}" for i in c["invariants"])
    files = "\n\n".join(f"### {path}\n\n```ruby\n{text}\n```" for path, text in sources.items())
    if standard is None:
        tail = f"## First look\n\n{explored}\n"
    else:
        sk, messages = standard
        holes = "\n".join(f"* {x}" for x in sk.holes) or "* (none: the prover wrote every part)"
        tail = f"""## The prover's proof

The prover wrote the standard proof through the program logic
(`Books/Contracts/prover/skeleton.py`): every derivation, the method's
specification and the assembly, with `logic_vc` doing the routine part of each
verification condition. It does not check yet. Complete it: change only what is
missing or what Lean rejects, keep the rest, and submit the whole proof with
`check_proof`. What the prover could not write is `sorry`:

{holes}

```lean
{sk.text}
```

What Lean says about it, after the header:

```
{messages[-6000:].strip() or "(nothing)"}
```

`result` is the method's answer as a function of the theorems' Integers, and
`Pin` what the precondition program establishes, which the method may assume.
Errors in a theorem that uses a `sorry` above it (the post triple and `proof` use
`result`) are usually that hole's, not their own: fill the holes first.

Each `logic_vc` leaves only what it could not close, already reduced: parameter
reads rewritten, readers called, branches split with the condition as a
hypothesis (`p_y < p_x`, `¬ p_y < p_x`), Integer comparisons unfolded. What is
left is usually an Integer fact. Close it after the `logic_vc` with `omega`,
`simp [h]`, `split <;> omega` or `ac_rfl`; `all_goals` reaches every goal it
left. If a goal still has `CallThen`, `OperandsThen` or `Branches` in it, `repeat
vc_step` continues the walk from it, and `vc_finish` tries the finishes above.
Do not read the tactic's source to learn this.

Every name the proof needs is opened in the header. A `run_lean` block you keep
is seen by later runs; `check_proof` needs only `proof` if the rest is kept.
"""
    return f"""Prove the contract of `{c["owner"]}{"." if c["kind"] == "singleton" else "#"}{c["method"]}`.

## The Ruby source

{files}

Invariant hints the programmer wrote in the method (checked at run time under CRuby,
not trusted):
{hints or "  (none)"}

## What testing found

{findings}

## The header of the Lean file

```lean
{h.text}
```

{tail}"""


@dataclass
class Result:
    proved: bool
    proof: str | None = None
    audit: str | None = None
    uses: list[str] | None = None
    turns: int = 0
    reason: str = ""
    transcript: list = field(default_factory=list)


def _clip(text: str, limit: int = TOOL_OUTPUT_LIMIT) -> str:
    if len(text) <= limit:
        return text
    head = text[: limit * 3 // 4]
    tail = text[-limit // 4 :]
    return f"{head}\n… ({len(text) - limit} characters omitted) …\n{tail}"


def _inside(path: str) -> str | None:
    """`path` resolved inside the readable part of the repository, or None."""
    full = os.path.realpath(os.path.join(ROOT, path))
    for r in READ_ROOTS:
        base = os.path.realpath(os.path.join(ROOT, r))
        if full == base or full.startswith(base + os.sep):
            return full
    return None


def read_file(path: str, offset: int = 1, limit: int = 400) -> str:
    full = _inside(path)
    if full is None or not full.endswith(READABLE) or not os.path.isfile(full):
        return f"cannot read {path}: only .lean, .md and .rb files under {', '.join(READ_ROOTS)}"
    with open(full) as fh:
        lines = fh.readlines()
    start = max(offset, 1)
    chunk = lines[start - 1 : start - 1 + max(limit, 1)]
    body = "".join(f"{start + i:6}\t{line}" for i, line in enumerate(chunk))
    return body + (f"\n({len(lines)} lines in all)" if start - 1 + len(chunk) < len(lines) else "")


def search(pattern: str, path: str = "books/Books") -> str:
    full = _inside(path)
    if full is None:
        return f"cannot search {path}: only under {', '.join(READ_ROOTS)}"
    p = subprocess.run(
        ["grep", "-rnE", "--include=*.lean", "--include=*.rb", "--include=*.md", "-e", pattern, full],
        capture_output=True, text=True, timeout=60, check=False,
    )  # fmt: skip
    out = p.stdout.replace(ROOT + os.sep, "")
    lines = out.splitlines()
    if len(lines) > 80:
        return "\n".join(lines[:80]) + f"\n… {len(lines) - 80} more matches"
    return out or "no matches"


def _valid(block) -> str | None:
    """Why a tool call's input does not fit its schema, or None."""
    spec = next((t for t in TOOLS if t["name"] == block.name), None)
    if spec is None:
        return f"unknown tool {block.name}"
    data = block.input
    if not isinstance(data, dict):
        return "the input is not an object"
    for key in spec["input_schema"]["required"]:
        if key not in data:
            return f"missing {key}"
    for key, prop in spec["input_schema"]["properties"].items():
        if key in data and prop["type"] == "string" and not isinstance(data[key], str):
            return f"{key} must be a string"
        if key in data and prop["type"] == "integer" and not isinstance(data[key], int):
            return f"{key} must be an integer"
        if key in data and prop["type"] == "boolean" and not isinstance(data[key], bool):
            return f"{key} must be true or false"
    return None


class Prover:
    """One agent run on one contract."""

    def __init__(self, h: lean.Header, client=None, model: str = MODEL, effort: str = EFFORT,
                 max_turns: int = 60, log=None):  # fmt: skip
        self.h = h
        self.model = model
        self.effort = effort
        self.max_turns = max_turns
        self.log = log or (lambda msg: print(msg, file=sys.stderr, flush=True))
        self.client = client or _client()
        self.accepted: tuple[str, str, list[str] | None] | None = None
        self.session = lean.Session(h)

    def tool(self, block) -> tuple[str, bool]:
        """Run one tool call; the text to send back and whether it is an error."""
        problem = _valid(block)
        if problem:
            return json.dumps({"INVALID_INPUT": problem, "received": str(block.input)[:2000]}), True
        args = block.input
        if block.name == "run_lean":
            keep = bool(args.get("keep"))
            self.log(f"    run_lean ({len(args['code'])} chars{', keep' if keep else ''})")
            return _clip(self.session.run(args["code"], keep=keep)), False
        if block.name == "check_proof":
            self.log(f"    check_proof ({len(args['proof'])} chars)")
            outcome, whole = self.session.check(args["proof"])
            if outcome.ok:
                self.accepted = (whole, outcome.audit, outcome.uses)
                return "ACCEPTED", False
            return _clip(outcome.messages), True
        if block.name == "read_file":
            return read_file(args["path"], args.get("offset", 1), args.get("limit", 400)), False
        if block.name == "search":
            return search(args["pattern"], args.get("path", "books/Books")), False
        return f"unknown tool {block.name}", True

    def request(self, messages):
        with self.client.beta.messages.stream(
            model=self.model,
            max_tokens=MAX_TOKENS,
            thinking={"type": "adaptive"},
            output_config={"effort": self.effort},
            system=[
                {"type": "text", "text": system_prompt(), "cache_control": {"type": "ephemeral"}}
            ],
            cache_control={"type": "ephemeral"},
            tools=TOOLS,
            messages=messages,
            betas=[FALLBACK_BETA],
            extra_body={"fallbacks": "default"},
        ) as stream:
            return stream.get_final_message()

    def run(self, opening: str) -> Result:
        messages: list = [{"role": "user", "content": opening}]
        nudged = 0
        for turn in range(1, self.max_turns + 1):
            if lean.cancelled():
                raise lean.Cancelled
            started = time.time()
            try:
                msg = self.request(messages)
            except ValueError as e:  # a tool input the stream could not parse at all
                self.log(f"  turn {turn}: unparseable tool input ({e}); asking again")
                continue
            messages.append({"role": "assistant", "content": msg.content})
            usage = msg.usage
            self.log(
                f"  turn {turn} ({time.time() - started:.0f}s, {usage.input_tokens} in "
                f"+ {getattr(usage, 'cache_read_input_tokens', 0) or 0} cached, {usage.output_tokens} out): "
                f"{msg.stop_reason}"
            )
            if msg.stop_reason == "refusal":
                return Result(
                    False, turns=turn, reason="the model declined the request", transcript=messages
                )
            uses = [b for b in msg.content if b.type == "tool_use"]
            if msg.stop_reason == "max_tokens":
                results = [
                    {"type": "tool_result", "tool_use_id": b.id, "is_error": True,
                     "content": "the response hit max_tokens before this call was complete; send it again, shorter"}
                    for b in uses
                ]  # fmt: skip
                messages.append({"role": "user", "content": results or "Continue."})
                continue
            if not uses:
                text = "".join(b.text for b in msg.content if b.type == "text")
                if nudged >= 1 or re.search(
                    r"\b(false|counterexample|does not hold)\b", text, re.IGNORECASE
                ):
                    return Result(
                        False, turns=turn, reason=text.strip()[-2000:], transcript=messages
                    )
                nudged += 1
                messages.append(
                    {
                        "role": "user",
                        "content": "Continue: use the tools, and submit with check_proof.",
                    }
                )
                continue
            results = []
            for b in uses:
                out, err = self.tool(b)
                results.append(
                    {"type": "tool_result", "tool_use_id": b.id, "content": out, "is_error": err}
                )
            messages.append({"role": "user", "content": results})
            if self.accepted:
                proof, audit, uses = self.accepted
                return Result(True, proof=proof, audit=audit, uses=uses, turns=turn,
                              transcript=messages)  # fmt: skip
        return Result(
            False,
            turns=self.max_turns,
            reason="no proof within the turn limit",
            transcript=messages,
        )


def _client():
    try:
        import anthropic
    except ImportError:
        sys.exit("prove-contracts: the agent needs the Anthropic Python SDK: pip install anthropic")
    return anthropic.Anthropic()


def transcript_json(messages: list) -> str:
    def plain(x):
        if hasattr(x, "model_dump"):
            return x.model_dump(mode="json", exclude_none=True)
        if isinstance(x, list):
            return [plain(i) for i in x]
        if isinstance(x, dict):
            return {k: plain(v) for k, v in x.items()}
        return x

    return json.dumps(plain(messages), indent=1)


__all__ = ["BOOKS", "CONTRACTS", "Prover", "Result", "first_message", "system_prompt"]
