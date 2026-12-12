# `Books/ProgramLogic/` — a program logic for the model

This book is a Hoare logic over the model's own `Expr`. A proof about a Ruby
method follows the method's syntax, one rule per construct, and each rule is
proved sound against the model's `stepFn` once, in general. A proof in the logic
does not run the machine.

The judgment is in [`Triple.lean`](Triple.lean):

```lean
def Triple (W P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ m, RootClean m → W (idle m) → P (idle m) →
    ∃ v m', Finishes (resume m e) (.val v) m' ∧ RootClean m' ∧ W (idle m') ∧ Q v (idle m')
```

From any machine where `P` holds, evaluating `e` reaches a value `v`, and `Q`
holds of `v` and the machine it leaves. This is total correctness.

- **Where a run is observed.** `Finishes m a m'` says the run from `m` reaches
  its first *answer point* (`answerPoint`, an empty continuation with a value or
  a jump in flight) with answer `a`, at `m'`. A value reached from an empty
  continuation finishes with `.done` whatever the frame stack holds (`done_inv`),
  and `Finishes.returns` turns a value answer into `Books.Returns`.
- **Escapes.** A triple promises a value. An expression that ends in `return`,
  `break` or an exception has no triple. `Finishes` is answer-based, so posts for
  escapes can be added without changing it.
- **`RootClean`** (no Enumerator fiber is running or retained) holds at both ends
  of every triple. It is the condition under which a run composes with the
  continuation frames around it (`runA_pushK`).
- **Assertions** are Lean predicates on machines, read with nothing in flight
  (`idle`). So the rule for a literal is `P ⊢ Q v`.
- **`W`** is the world invariant: what every rule may assume of the machine, such
  as "`Integer#+` is the builtin". It is a parameter, so no rule depends on one
  program. A rule that needs a fact about the world takes it as a premise about
  `W` (`World.lean`), and a rule that changes the machine asks that its change
  keep `W`. A concrete world proves its facts once (`Worlds/`).

## Rules and the registry

A rule ([`Rule.lean`](Rule.lean)) is stated once, against the judgment as a
parameter, and carries its soundness proof as a field:

```lean
structure Rule where
  name : String
  form : Judge → Prop
  sem : form Triple
```

`Derivable R W P e Q` says the triple holds of every judgment closed under the
rules in `R`. The real `Triple` is one of them, so `Derivable.sound` gives the
triple. This is the type-soundness book's `Clink`
([`Registry/Spec.lean`](../TypeSoundness/Registry/Spec.lean)), with a triple as
the semantic reading.

[`Registry.lean`](Registry.lean) lists every rule. Its build fails if a rule's
soundness uses an axiom beyond Lean's three, or if two rules share a name.

| File | Rules |
|---|---|
| [`Rules/Structural.lean`](Rules/Structural.lean) | `conseq`, `exists_pre`, `pure_pre` |
| [`Rules/Literal.lean`](Rules/Literal.lean) | `int_lit`, `true_lit`, `false_lit`, `nil_lit`, `str_lit` |
| [`Rules/Local.lean`](Rules/Local.lean) | `local_read`, `local_write` |
| [`Rules/Seq.lean`](Rules/Seq.lean) | `seq_nil`, `seq_one`, `seq_cons` |
| [`Rules/If.lean`](Rules/If.lean) | `if_else`, `if_then` |
| [`Rules/IntOp.lean`](Rules/IntOp.lean) | `int_binop`: `a op b` on Integers, for any operator the world provides an `IntBinop` fact for |

## Deriving a triple: `derive_triple`

`derive_triple` ([`Tactic/DeriveTriple.lean`](Tactic/DeriveTriple.lean)) builds a
derivation by following the program. It works backwards from the postcondition,
so it fixes every assertion between statements itself, and it leaves one
verification condition: the precondition entails what the body needs. For
`Arith.distance` the whole proof of the body is:

```lean
theorem body_derivable … : Derivable registry W (Pre a b) body (Post a b) := by
  derive_triple using hW
  rintro m ⟨hr, ha, hb⟩
  simp [triple_simp, subV, Post, Good, hr, ha, hb]
  omega
```

The `using` terms settle side conditions, here that binding a local keeps `W`.
`triple_simp` is a simp set for the condition: locals after a binding,
truthiness, the operators' values.

The tactic names no rule. It applies the lemmas tagged `@[triple_rule]`
([`Tactic/Backward.lean`](Tactic/Backward.lean)): each registered rule, stated so
its premises can be handled last to first. A new rule is used by the tactic once
it has such a lemma. Side conditions are tried only when nothing in them is still
unknown, except by `assumption`, so the tactic cannot close a goal by choosing an
unknown that another goal depends on.

## The other files

| File | What it says |
|---|---|
| [`Finishes.lean`](Finishes.lean) | Runs to an answer point: one step, and composition under extra continuation frames (`Finishes.pushK`), which every compound rule's proof uses |
| [`Locals.lean`](Locals.lean) | Locals in assertions: reading and binding ignore what is in flight, and `FrameReady`, the frame shape under which a bound local reads back |
| [`World.lean`](World.lean) | Facts a world invariant provides to rules. `IntBinop W op f`: in every machine of `W`, sending `op` to two Integers is one step to `f x y` |
| [`Worlds/HeapWorld.lean`](Worlds/HeapWorld.lean) | `HeapWorld H₀`: machines whose heap is `H₀`'s objects, then any others. An `IntBinop` fact for it is one statement about `invoke` |
| [`Worlds/Booted.lean`](Worlds/Booted.lean) | The booted core library's world, and its `IntBinop` facts for `+ - * < <= > >= ==`, each checked by one kernel evaluation of `invoke` (about four seconds for the eight) |
| [`IntOps.lean`](IntOps.lean) | The comparison builtins' results, restated with `decide` |
| [`Examples/IfLocals.lean`](Examples/IfLocals.lean) | A body with an `if` over locals, derived from the registry by hand, one `Closed.rule` per construct: what `derive_triple` builds |
| [`Examples/Distance.lean`](Examples/Distance.lean) | `Arith.distance`: an assignment, an `if` without `else` and two operators, derived by `derive_triple`, and its result in the booted world |
| [`Examples/Clamp.lean`](Examples/Clamp.lean) | `Arith.clamp`'s body, derived by `derive_triple` in any world with `Integer#<` and `Integer#>`, and its postcondition in the booted world |

## Build

```sh
cd books && lake build ProgramLogic
```

The book imports the model, `Books/Lib/`, and lemmas from `Books/Metatheory/` and
`Books/TypeSoundness/` (`Conformance/Core/` for runs to an answer point,
`Denotation/Local.lean` for locals). [`PLAN.md`](PLAN.md) is the work still
ahead.
