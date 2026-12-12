# Plan: a program logic for Ruby contracts, with rules that grow

This is a hand-off plan for a prototype. It says what to build, what already exists
to build it from, the order to build it in, and when each step is done. Read it
whole before starting. Where it says "check", the claim has not been verified and
the first job is to verify it.

## Why

`bin/prove-contracts` states a contract as a theorem about the model's `stepFn`.
Today a proof is mostly evaluation: `kernel_rfl` theorems of the form
`stepN k M = some (after k M)`, stitched together where the kernel cannot decide a
branch. There are two problems with that.

1. **It is slow, and the cost does not depend on the step count.** Measured on the
   `Playground.nonemptyidentity` header with `lake env lean`:

   | File | Time |
   |---|---|
   | the header alone | 0.65 s |
   | plus one `kernel_rfl` fact about `m₀` (its heap size) | 2.3 s |
   | plus one step theorem, 1 transition | 2.5 s |
   | plus one step theorem, 16 transitions | 2.5 s |
   | plus two step theorems | 4.2 s |

   Each `kernel_rfl` declaration costs about 1.7 s. Almost all of that goes to
   reducing `m₀ := finished 100000 defs` again, because the kernel shares no
   reductions between declarations. An agent's proof has about 25 of them and is
   re-checked on every `run_lean` call, so one proof took 43 turns and about 11
   minutes.
2. **Evaluation can't do induction.** Loops whose trip count depends on an input,
   `each` over an array of unknown length, and recursion all need an argument by
   induction, and a run of the machine gives a proof nothing to induct on.
   Recursion is unsupported today for this reason.

A program logic fixes both. A proof follows the program's syntax: `seq` and `if`
split, a loop takes an invariant and a measure, and a call uses the callee's own
proved contract. Each rule is proved sound against the machine **once**, in
general, so a contract proof doesn't run the machine at all, except for a few
facts about the program's own definitions in `m₀`.

## The pattern this follows

The type-soundness book (`books/Books/TypeSoundness/`) has a type checker whose rule
set can grow, and no rule can be added without its soundness proof. Read these
before designing anything:

- `TypeSoundness/Registry/Spec.lean`: `Clink`. A rule is written once as
  `form : F → Prop`, with the judgment abstracted as a parameter. `syn : form S` is
  the syntactic reading, and `sem : form T` is the semantic reading. `sem` is a
  field, so a rule without a proof cannot be built. A derivation is a term
  polymorphic in the family, so it uses only registered rules, and soundness is
  one line (`closed_target`).
- `TypeSoundness/Registry/Registration.lean`: `register_dclink`, the command that
  registers a rule and refuses bad ones mechanically. For example, it refuses a
  rule whose premises mention a judgment the family does not carry.
- `TypeSoundness/Registry/README.md`: how a rule is enabled.

The program logic uses the same device, with a Hoare triple as the semantic
reading in place of `SemSafeA`.

## What already exists to build on

| What | Where | Use |
|---|---|---|
| The model's syntax `Expr`, `Machine`, `Ctl`, `Kont`, `Frame` | `ruby-lean/RubyCore/Syntax.lean`, `RubyCore/Machine.lean` | The logic is over the model's own `Expr`, not the checker's. Contracts are stated over it |
| `stepFn`, `run` | `ruby-lean/RubyCore/Interp.lean` | The semantics the rules are sound against |
| `stepN`, `Reaches`, `Returns` | `books/Books/Lib/Exec.lean` | `Returns m v m'`: normal termination |
| `ReturnsIn`, cut-point invariants | `books/Books/Lib/Invariant.lean` | Prior art for the loop rule |
| `Progress`, `Preserved`, `Preserved.returns` | `books/Books/Contracts/Contract.lean` | Total correctness from an invariant with a measure. This is close to the `while` rule's soundness proof already |
| `resume m e` = `{ m with ctl := .eval e, kont := [] }` | `Contract.lean` | Where a triple starts an expression |
| `HoldsAt`, `CallReturns`, `bindIn`, `world`, `denM` lemmas | `books/Books/Contracts/Denotation.lean` | The contract statement the logic must conclude |
| `Answer`, `runA`, `answerPoint`, `deliverA` | `TypeSoundness/Conformance/Core/AnswerBase.lean` | A run's outcome as a value or an escape (`return`, `break`, an exception). Useful for postconditions |
| `run_pushK`, `runA_pushK` (needs `CatchFree K`, `RootClean m`) | `TypeSoundness/Conformance/Core/Answer.lean` | Running `e` under extra continuation frames is running it alone, then continuing. **This is what makes `seq` and argument evaluation compositional** |
| `stepFn_frame` (needs `ContextFree K`) | `Metatheory/Framing/RootFrameStep.lean` | The same fact, for one step |
| `RunSpec.step`, `RunSpec.answer`, rule-local proofs | `TypeSoundness/Judgment/Run.lean`, `Judgment/JudgeA.lean`, `Rules/` | Semantic rule proofs written this way already exist for typing, including method rules (`Judgment/MethodRules.lean`, `Rules/Method/`). Reuse the proof techniques, and lemmas where they fit |
| `ancestors_congr_grow`, heap read/grow lemmas | `Metatheory/Heap/` | Facts about `m₀` (method lookup, constants) stay true as the heap grows |
| `done_inv` | `Metatheory/Machine/NotDone.lean` | Where a run finishes. Use it to confirm when `.done` happens |

## Design

### 1. The triple

Built: `Triple.lean`, described in `README.md`. A triple observes the run up to its
first answer point (`runA`), promises a value there, and carries `RootClean` at both
ends. Assertions read machines through `idle`. Escapes (`return`, `break`,
exceptions) have no triple yet. When a method body with an early `return` is needed,
give `Triple` an answer-based postcondition (`Q : Answer → Machine → Prop`, with
`.esc (.retJ v target)` for "returned `v` to `target`"); `Finishes` is already
answer-based.

### 2. Assertions

Assertions are plain Lean predicates on machines, so side conditions are ordinary
Lean goals (`omega`, `simp`). Write a few helpers and their lemmas: the local `x`
in the running frame (`lvar m x = some v`, which reads `m.frames`/`m.stack` and
follows `localAlias`), and `denM` for typed values. Don't build an assertion
syntax. If it's needed later, it can come then.

### 3. The world invariant `W`

A rule for `1 + 2` is only sound if nobody redefined `Integer#+`. A call rule is
only sound if the method table says what the proof thinks it says. Both are facts
about the program's world, so make them one invariant `W` that every triple
assumes and preserves:

- `RootClean m` (for `run_pushK`);
- the program's method tables and constants are those of `m₀` (or are unchanged
  from them), so a lookup proved once on `m₀` holds everywhere;
- the core classes' methods are the builtins, for the builtins the rules cover.

Prove `W (world m₀ …)` once per program. This is the only place the contract proof
evaluates `m₀`: one or a few `kernel_rfl`/`decide` facts, not 25. The type-soundness
book's `StateOk` and `Framed` (`TypeSoundness/Conformance/Core/`) are the same idea
for typing.

The triple is indexed by `W`. Rules quantify over `W`, with hypotheses such as
"`W` implies `Integer#+` is the builtin", so the rules don't depend on any one
program.

### 4. Rules, the registry, and soundness

Built: `Rule.lean` and `Registry.lean`. `Derivable` is kept: a derivation over
`registry` takes each rule with `Closed.rule`, which proves the membership itself,
so derivations stay short (`Examples/IfLocals.lean`).

### 5. The rules still to add

Structural and syntax-directed rules:

- a frame rule for assertions about objects `e` doesn't touch. Add this one late,
  only when an example needs it;
- `while'`, with an invariant and a `Nat` measure. Use `Preserved.returns`
  (`Books/Contracts/Contract.lean`) for soundness, or prove the loop directly over
  `Finishes` by induction on the measure.

Built: `Spec`, the `call` rule, `spec_of_body`, `spec_of_step`, and the array
argument's builtins (`push`, a reader such as `last`, `equal?`), described in
`README.md`. What is still ahead:

- more builtins on the array argument: `size`/`length`, `[]`, `==`. Each is one
  more `*_spec_of` lemma in `Worlds/ArrayArg.lean` and one more conjunct of a
  world's dispatch fact. `push` with a non-Integer argument takes another path in
  the model (it defers to a prelude method), so its specification needs an
  Integer;
- a call with an implicit receiver (`foo(x)`, `.send none …`), and a method with
  optional, rest, keyword or block parameters. `spec_of_body` covers required
  positional parameters only;
- a call does not carry the caller's facts across it unless the specification
  says so through its ghost (the builtins' do, with the caller's frames).
  `spec_of_body` cannot yet say the callee left the caller's frame alone, since a
  triple says nothing about frames other than the current one. A method call
  followed by a read of the caller's locals needs that: give the triple a
  postcondition on the frames below the current one, or a frame rule;
- **recursion** (after the prototype): `spec_of_body` with the specification
  assumed for calls whose measure is smaller. It's sound by strong induction on
  the measure. This is what makes recursive methods provable at all.

### 6. From triples to the contract statement

Built: `Contract.lean` (`holdsAt_of_triples`), with the precondition and
postcondition proved by the logic too, and three contracts proved through it
(`Books/Contracts/Proved/ListsAdd.lean`, `ArithClamp.lean`, `PlaneDot.lean`).

What milestone 3 measured, and what follows from it: the kernel reduces `m₀` again
in every declaration that runs the machine on it. With `m₀` written out as a term
(`Books/Contracts/MachineTerm.lean`) that costs 0.5 to 1.7 s per step theorem. The
logic's proof needs `m₀` in one declaration (`world_dispatch`) and nowhere else.
Two things keep it that way, and a world for another program has to follow them:

- every fact that needs the kernel to evaluate `m₀` goes in the one declaration;
- every lemma over those facts is proved for a variable heap or machine and only
  instantiated with `m₀`. A proof step that compares a closed term mentioning `m₀`
  (`m₀.heap.objs.size` against `slot m₀ 0`, say) makes the kernel evaluate it.

The same grouping would speed up the kernel-stepping proofs too, independently of
the logic: `bin/prove-contracts` could ask for one conjunction of step facts.

A world's facts are generated per program by `bin/prove-contracts`
(`Books/Contracts/prover/world.py`): the constant, the method's entry, one
dispatch per builtin, and for object arguments their world and a specification
per field-reading method.

### Object arguments and aliasing

An object argument's type comes from the type checker (`.inst` with the fields
its `initialize` is proved to set), and the statement makes each argument a new
object. The prover uses that statement only when aliasing cannot matter: every
field has an immediate type, and nothing writes an instance variable after
`initialize`. A separation logic over the heap, as an extension of this logic,
would lift both conditions: a precondition could say which arguments are
distinct objects, and a triple could say which objects a method leaves alone,
which is also the frame rule `spec_of_body` lacks.

### 7. How the rule set grows

A rule is a Lean file with one `Rule` value: its `form`, and its `sem` proof as the
obligation. The registry imports every rule file and lists the rules, like
`TypeSoundness/Registry/ActiveProofs.lean` and `Registry.lean`.

A registration command (`register_rule`), modelled on `register_dclink`, refuses
mechanically:

- a rule that mentions a program-specific constant (`m₀`, a program's `Expr`, a
  `Books.Contracts.Proved.*` name). Check `form`'s used constants against an
  allowlist of namespaces;
- a rule whose `sem` uses an axiom beyond Lean's three (`#guard_msgs` on
  `#print axioms`, as `Proved/*.lean` already does);
- a second rule with the same name.

Built for the agent (`README.md`, "Adding a rule"; `Books/Contracts/README.md`):
typed headers import the logic, the prompt teaches it and lists the registry and
the `@[triple_rule]` lemmas read from their files, the agent may also prove
without it, and the server keeps what each accepted proof used (`#logic_uses`,
`GET /v1/logic-usage`). What is still ahead:

1. When no rule fits, the agent proves the general lemma it needs inside its proof,
   as a rule in all but name. Give it a form to propose one in: a `Rule` value
   with its `sem`, checked by `register_rule` in its proof text, and recorded by
   the server as a proposal.
2. A proposed rule goes in a separate directory (`ProgramLogic/Rules/Proposed/`),
   and a contract proof that uses it is accepted, since its `sem` makes it sound
   either way. It joins the registry only through a reviewed PR. The usage
   records show which proposals are worth promoting.

A contract's world facts are generated into its header
(`Books/Contracts/prover/world.py`). What is left for the agent is mechanical
too for a method whose specification is its contract: the method's `Spec` from
its body, and the three derivations, whose verification conditions `simp` and
`omega` often close. A prover-side attempt with that template, before the agent,
would prove such contracts with no agent at all.

## Milestones

Do them in order, and commit each step as it lands.

| # | Work | Done when |
|---|---|---|
| 4 | `while'` with invariant and measure | `Arith.sum_to` from `examples/arith`, which has no proof today, proved. Its loop body calls `invariant { … }` (from `runtime/contracts`), so the rule must step over that call, and could take the loop invariant from it |
| 5 | Recursion | A recursive method's contract proved (add a small example program) |
| 6 | Agent integration, the rest: `register_rule`, proposed rules | The agent proves one contract in the playground using the logic, and contributes at least one rule while doing so |

Milestone 4 completes the prototype, and 5 and 6 come after it.

## Where things go

- The logic is its own book, `books/Books/ProgramLogic/`, built by the
  `ProgramLogic` library in `books/lakefile.toml` (glob `Books.ProgramLogic.+`).
  It imports the model, `Books/Lib/` and the lemmas it needs from
  `Books/Metatheory/` and `Books/TypeSoundness/`, and from `Books/Contracts/` only
  the contract statement (`Contract.lean`, `Worlds/ArrayArg.lean`) and, in
  `Examples/`, the contracts it proves. The lakefile entry is codeowned, so
  it goes to the owner in a pull request of its own.
- Write a `ProgramLogic/README.md` that describes what exists, in the style of
  `TypeSoundness/README.md`. Remove this plan, or reduce it to what is still
  ahead, once the work it describes is done.
- Build with `cd books && lake build Books.ProgramLogic.<File>`. Don't run the
  full `make check` locally for PR work: CI runs it.

## Rules of this repository that apply

From `AGENTS.md`, plus standing preferences:

- No `sorry`, no `native_decide`, and no new axioms. Every theorem's axioms are
  Lean's three.
- No lint suppressions of any kind.
- Codeowned files need their own PR: `Makefile`, `.rubocop.yml`, `pyproject`,
  `books/lakefile.toml`, top-level `scripts/`, CI.
- Names a newcomer can read: `Triple`, `Rule`, `Spec`, `register_rule`, not
  coinages.
- Documentation describes the present, not history or plans (this file excepted
  while it is a plan).
- Commit in small, coherent steps as you go.

## Risks

- **Generic dispatch is hard to prove.** `spec_of_body` has to step through
  `send` for an arbitrary machine satisfying `W`. The type-soundness book's method
  rules did this for typing, so start from them, not from scratch.
- **`W` may be expensive to state.** "The program's method tables are unchanged"
  has to survive allocation and assignment. Use `Metatheory/Heap/` (allocation
  doesn't change lookups) to keep it cheap. If it is still a burden, narrow `W` to
  exactly the lookups the program's calls use.
- **Builtin gates.** `Builtins.run` checks every argument (byte strings, Complex)
  before it dispatches. A builtin rule pays for that once, in its `sem` proof, but
  it may need value-shape hypotheses (`denM .int`). Keep those as rule premises.
- **The time win is a prediction.** Milestone 3 measures it. If the logic's proofs
  are not clearly faster, the other fix still applies: write `m₀` into the file
  as a literal, so each `kernel_rfl` stops re-running the definitions. Say which
  one the measurement favours.
