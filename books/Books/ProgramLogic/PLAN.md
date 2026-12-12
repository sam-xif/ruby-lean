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

Start from this and change it if the soundness proofs push back:

```lean
namespace Books.ProgramLogic

abbrev Assn := Machine → Prop
abbrev Post := Value → Machine → Prop

/-- Total correctness: from any machine `P` holds of, `e` terminates normally, and
`Q` holds of its value and the machine it leaves. `W` is the world invariant every
rule preserves (§3). -/
def Triple (W : Assn) (P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ m, W m → P m → ∃ v m', Returns (resume m e) v m' ∧ W m' ∧ Q v m'
```

Points to settle in milestone 0:

- **Check** that a value at `kont := []` finishes with `.done` even inside a method
  frame (`stack` not empty). If it doesn't, `resume` is the wrong starting point,
  and the triple should run until an answer point instead (`runA`, `answerPoint`).
- **`return` in a method body is a jump**, not a value. Either the postcondition
  takes an `Answer` (`Q : Answer → Machine → Prop`, with `.esc (.retJ v target)` meaning
  "returned `v` to the frame `target`"), or the prototype declines bodies with an early `return`. Make
  the triple answer-based if it's cheap. It also leaves room for rules about
  exceptions later.
- `run_pushK` needs `RootClean m` and `CatchFree K`. Put `RootClean` in `W`, so every
  rule gets it and must keep it.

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

Follow `Clink`:

```lean
/-- The judgment, abstracted: anything with the shape of a triple. -/
abbrev Judge := Assn → Assn → Expr → Post → Prop

structure Rule where
  name : String
  /-- The rule, written once against a judgment parameter. -/
  form : Judge → Prop
  /-- Its soundness: the rule holds of the real triple. A field, so a rule cannot be
      built without it. -/
  sem : form Triple

def Closed (R : List Rule) (J : Judge) : Prop := ∀ r ∈ R, r.form J

/-- Derivable from the rules in `R` only. -/
def Derivable (R : List Rule) (W P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ J, Closed R J → J W P e Q

theorem Derivable.sound {R W P e Q} (h : Derivable R W P e Q) : Triple W P e Q :=
  h Triple (fun r _ => r.sem)
```

A rule's `form` has premises of two kinds: judgments (`J W P₁ e₁ Q₁`) and ordinary
Lean propositions (entailments, `W` facts). For example, sequencing:

```lean
def seq2 : Rule where
  name := "seq2"
  form J := ∀ W P Q R e₁ e₂, J W P e₁ (fun _ => Q) → J W Q e₂ R → J W P (.seq [e₁, e₂]) R
  sem := by …   -- the obligation: run_pushK with K = [.seqK [e₂]]
```

Decide in milestone 1 whether `Derivable` earns its place. Soundness doesn't need
it: each `sem` is already a theorem about `Triple`, so a proof that applies the
`sem` fields directly is sound whatever rules it uses. What `Derivable` adds is that
a contract proof uses only registered rules. That keeps proofs inside the curated
vocabulary, and it gives a syntactic object a tactic can build. The type-soundness
book needed it because its checker is executable. Here the value is discipline and
search. If building derivations is awkward (membership proofs `r ∈ R`; see how
`Spec.lean` §4 writes derivations in one line), keep `Rule` and the registry, and
let proofs use `r.sem` directly.

### 5. The first rules (prototype scope)

Structural rules:

- consequence (strengthen `P`, weaken `Q`);
- existential and pure-fact extraction from `P`;
- a frame rule for assertions about objects `e` doesn't touch. Add this one late,
  only when an example needs it.

Syntax-directed rules:

- literals: `int`, `str` (allocates), `tru`, `fls`, `nil`;
- `var .lvar x` and `vasgn .lvar x e`;
- `seq` (any length, by induction, or `seq2` plus a normalisation);
- `if'`, with both branches under `P ∧ truthy` and `P ∧ ¬truthy`;
- `while'`, with an invariant and a `Nat` measure. Use `Preserved.returns` for
  soundness.

Builtin sends, each under a `W` hypothesis that the method is the builtin:

- Integer `+ - * < <= > >= ==`, on operands given by sub-triples;
- then `Array#push`, `Array#size`/`length`, `Array#[]`, `Array#==`. These are the
  ones the existing array contracts use. `Denotation.lean`'s `array_eq_self`
  shows what the `Builtins.run` gates cost.

Calls to the program's own methods:

- a **method specification**: `Spec owner meth (pre : List Value → Assn)
  (post : List Value → Post)`, meaning every call with arguments satisfying `pre`
  returns, and `post` holds;
- `call` rule: given `W`'s lookup fact for `owner.meth`, argument sub-triples, and
  a `Spec`, derive a triple for the `send`;
- `spec_of_body`: a `Spec` follows from a triple for the method's body in the
  callee frame (parameters bound to the arguments). This is the hardest soundness
  proof, because it steps through dispatch generically
  (`RubyCore/Interp/Send.lean`, `Dispatch.lean`). Limit it to required positional
  parameters, no block, a constant or `self` receiver, and decline the rest;
- **recursion** (after the prototype): `spec_of_body` with the specification
  assumed for calls whose measure is smaller. It's sound by strong induction on
  the measure. This is what makes recursive methods provable at all.

### 6. From triples to the contract statement

Prove a bridge theorem: a `Spec` for `Owner.meth` whose `pre` is "typed and the
precondition accepts" and whose `post` is "`denM ret` and the postcondition accepts"
gives `HoldsAt` for every machine of the world (`Denotation.lean`). Preconditions
and postconditions are themselves Ruby programs (`AcceptsAt`). Either prove them
with the same logic, or keep evaluating them, since they are usually short. Pick
whichever is simpler for the examples.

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

How agents contribute:

1. In `prover/agent.py`, the agent's prompt lists the registry, generated from the
   rule files: name, conclusion head (`seq`, `send "+"`, …), and the statement. It
   also gets a way to find rules by the head of the expression it is stuck on. The
   existing `search` tool over the rules directory may be enough at first.
2. When no rule fits, the agent writes a new rule with its `sem` proof and checks
   it with `run_lean`, like any other proof.
3. A contributed rule goes in a separate directory (`ProgramLogic/Rules/Proposed/`), and a
   contract proof that uses it is accepted, since its `sem` makes it sound either
   way. It joins the registry only through a reviewed PR. The server records
   which rules accepted proofs actually use, so it's clear which proposals are
   worth promoting.

## Milestones

Do them in order, and commit each step as it lands.

| # | Work | Done when |
|---|---|---|
| 0 | Spike. Settle §1's open points by reading `done_inv` and `run_pushK`, then prove the soundness of `seq2` alone, with `W := RootClean` | `seq2.sem` builds. If it can't be proved, stop and report which definition of `Triple` the proof needed |
| 1 | `Triple`, `W`, `Rule`, `Derivable` (or not; see §4), the structural rules, literals, locals, `seq`, `if'` | A worked example in `ProgramLogic/Examples/` proves a triple for a straight-line body with an `if` over integer locals, using only registered rules |
| 2 | Integer builtin rules, and `W` proved for one real world | Re-prove `Arith.clamp`'s body (`examples/arith`) with the logic |
| 3 | `Spec`, `call`, `spec_of_body`, and the bridge to the contract statement | One existing contract from `Proved/` (`DistanceBetween` or `ListsAdd`) proved through the logic. Measure its check time against the existing proof and report both |
| 4 | `while'` with invariant and measure | `Arith.sum_to` from `examples/arith`, which has no proof today, proved. Its loop body calls `invariant { … }` (from `runtime/contracts`), so the rule must step over that call, and could take the loop invariant from it |
| 5 | Recursion | A recursive method's contract proved (add a small example program) |
| 6 | Agent integration: `register_rule`, the rule index in the prompt, proposed rules, usage records | The agent proves one contract in the playground using the logic, and contributes at least one rule while doing so |

Milestones 0–4 are the prototype, and 5 and 6 come after it. Report after
milestone 0 and after milestone 3. Those are the points where the design either
holds or needs to change.

## Where things go

- The logic is its own book, `books/Books/ProgramLogic/`, built by the
  `ProgramLogic` library in `books/lakefile.toml` (glob `Books.ProgramLogic.+`).
  It imports the model, `Books/Lib/` and the lemmas it needs from
  `Books/Metatheory/` and `Books/TypeSoundness/Conformance/Core/`, and nothing from
  `Books/Contracts/` except in `Bridge.lean`, which states the contract the logic
  concludes. Files: `Triple.lean`, `Rule.lean`, `Rules/<Area>.lean`,
  `Registry.lean`, `Bridge.lean`, `Examples/`. The lakefile entry is codeowned, so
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
