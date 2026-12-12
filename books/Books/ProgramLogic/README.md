# `Books/ProgramLogic/` — a program logic for the model

This book is a Hoare logic over the model's own `Expr`. A proof about a Ruby
method follows the method's syntax, one rule per construct, and each rule is
proved sound against the model's `stepFn` once, in general. A proof in the logic
does not run the machine.

The judgment is in [`Triple.lean`](Triple.lean):

```lean
def Triple (W P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ m, RootClean m → W (idle m) → P (idle m) →
    ∃ v m', Finishes (resume m e) (.val v) m' ∧ RootClean m' ∧ m'.stack = m.stack ∧
      W (idle m') ∧ Q v (idle m')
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
- **The frame stack** is the same at both ends: an expression that finishes
  normally pops every frame it pushed. A method call relies on this to return to
  its caller's frame.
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
| [`Rules/Const.lean`](Rules/Const.lean) | `const_top`: a constant read at the top level, from the world's `TopConst` fact |
| [`Rules/Call.lean`](Rules/Call.lean) | `call`: `a.meth(e₁, …)` for a method with a `Spec`. The arguments are an `ArgsJ` premise ([`Rules/Args.lean`](Rules/Args.lean)), one judgment per argument, so one rule covers any number |

## Methods and calls

A call is proved from the callee's specification, not by entering it
([`Spec.lean`](Spec.lean)):

```lean
def Spec (W : Assn) (meth : String) (G : Type) (pre : G → Value → List Value → Assn)
    (post : G → Value → List Value → Post) : Prop
```

For every ghost `g : G`, calling `meth` on a receiver `r` with arguments `args`
from a machine of `pre g r args` finishes back in the caller's frame, in a machine
of `post g r args v`. The ghost ties the two together: `push`'s is the array's
elements before the call, so its postcondition says they gained one; a builtin that
changes nothing takes the caller's frames, so its postcondition can say they are as
they were, which carries the caller's locals across the call.

`Spec` is about the dispatch, `invoke`, so a builtin and a method of the program
meet the same statement. Two lemmas give one:

- `spec_of_body` ([`Method.lean`](Method.lean)), for a method of the program: a
  triple for its body, from the parameters bound (`Entered`) and `pre` to `post`.
  It needs the world's `MethodEntry` fact, that calling the method pushes a frame
  with the parameters bound and continues with the body. `pre` and `post` may read
  the heap but not the frames (`FrameFree`), since the body runs in a frame of its
  own. Only required positional parameters are covered;
- `spec_of_step` ([`Builtin.lean`](Builtin.lean)), for a builtin whose dispatch is
  one step to a value and a heap.

## Contracts

[`Contract.lean`](Contract.lean) proves a contract in the typed form
(`Books/Contracts/Denotation.lean`, `HoldsAt`) from one triple per program: the
precondition, the call, and the postcondition, each run from the fresh top-level
frame the statement gives it (`holdsAt_of_triples`). A run is deterministic, so the
precondition's triple says what its accepting means.

[`Examples/ListsAdd/`](Examples/ListsAdd/) proves `Lists.add`'s contract this way,
the same statement `bin/prove-contracts` wrote for
[`Proved/ListsAdd.lean`](../Contracts/Proved/ListsAdd.lean). `World.lean` holds
the facts about the program's machine `m₀`: the constant `Lists`, the entry into
`Lists.add`, and `push`, `last`, `equal?` and Integer `==` on the array argument.
They are one declaration, `world_dispatch`, because the kernel rebuilds `m₀`, which
means running the program's definitions, once per declaration that needs it. The
specifications over them are proved once for any heap
([`Worlds/ArrayArg.lean`](Worlds/ArrayArg.lean)) and only instantiated, so their
checks do not rebuild it either. `Proof.lean` derives `Lists.add`'s body and the
contract's three programs with `derive_triple`.

| Proof of `Lists.add`'s contract | Check time |
|---|---|
| [`Proved/ListsAdd.lean`](../Contracts/Proved/ListsAdd.lean): the programs run by `kernel_rfl` step theorems | 8.5 s |
| `Examples/ListsAdd/World.lean`: the world's facts | 1.9 s |
| `Examples/ListsAdd/Proof.lean`: the derivations and the bridge | 0.12 s |

Times are `lake env lean` on the file, less the time to load its imports; the
median of five runs. Both proofs build on the same header, whose `m₀` is the
machine written out as a term and checked once against the definitions' run
(`m₀_finished`, about 1.6 s, in the header). Each of the step theorems still
takes 0.5 to 1.7 s, so `world_dispatch`'s grouping still pays: the kernel reduces
the written-out `m₀` again in each declaration that runs the machine on it.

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
it has such a lemma. Argument lists are derived one argument at a time, by two
lemmas of their own.

A rule's facts (`IntBinop`, `TopConst`, `Spec`: the definitions labelled
`@[triple_fact]`) must be hypotheses, or the tactic tries the next lemma. That is
how `x < y` and `Foo.bar(y)`, the same shape of send, are told apart. Other side
conditions are tried only when nothing in them is still unknown, except by
`assumption`, so the tactic cannot close a goal by choosing an unknown that another
goal depends on.

## The other files

| File | What it says |
|---|---|
| [`Finishes.lean`](Finishes.lean) | Runs to an answer point: one step, and composition under extra continuation frames (`Finishes.pushK`), which every compound rule's proof uses |
| [`Locals.lean`](Locals.lean) | Locals in assertions: reading and binding ignore what is in flight, and `FrameReady`, the frame shape under which a bound local reads back |
| [`World.lean`](World.lean) | Facts a world invariant provides to rules. `IntBinop W op f`: in every machine of `W`, sending `op` to two Integers is one step to `f x y`. `TopConst W n v`: `Object`'s constant `n` is `v` |
| [`Worlds/HeapWorld.lean`](Worlds/HeapWorld.lean) | `HeapWorld H₀`: machines whose heap is `H₀`'s objects, then any others. An `IntBinop` or `TopConst` fact for it is one statement about the heap `H₀` |
| [`Worlds/ArrayArg.lean`](Worlds/ArrayArg.lean) | A typed contract's array argument, the first object after `H₀`'s, and specifications for `push`, a reader such as `last`, and `equal?` on it, each from one dispatch fact |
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
`Denotation/Local.lean` for locals). `Contract.lean` and `Worlds/ArrayArg.lean`
import `Books/Contracts/Denotation.lean`, the contract statement, and
`Examples/ListsAdd/` imports the contract it proves. [`PLAN.md`](PLAN.md) is the work still
ahead.
