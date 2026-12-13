# `Books/ProgramLogic/` — a program logic for the model

This book is a Hoare logic over the model's own `Expr`. A proof about a Ruby
method follows the method's syntax, one rule per construct, and each rule is
proved sound against the model's `stepFn` once, in general. A proof in the logic
does not run the machine.

The judgment is in [`Triple.lean`](Triple.lean):

```lean
def Triple (W P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ m, RootClean m → W (idle m) → P (idle m) →
    ∃ v m', Finishes (evalIn m e) (.val v) m' ∧ RootClean m' ∧ m'.stack = m.stack ∧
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
| [`Rules/Call.lean`](Rules/Call.lean) | `method_call`: `a.meth(e₁, …)` for a method with a `Spec`. The arguments are an `ArgsJ` premise ([`Rules/Args.lean`](Rules/Args.lean)), one judgment per argument, so one rule covers any number |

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

The contract prover's typed headers import the logic
([`ContractProofs.lean`](ContractProofs.lean)) and open its namespace, so its agent
can prove a contract this way (`Books/Contracts/README.md`). Two contracts in
[`Books/Contracts/Proved/`](../Contracts/Proved/) are proved so:
[`ListsAdd.lean`](../Contracts/Proved/ListsAdd.lean), with an array argument,
[`ArithClamp.lean`](../Contracts/Proved/ArithClamp.lean), with Integer arguments
only, and [`PlaneDot.lean`](../Contracts/Proved/PlaneDot.lean), with two object
arguments. The prover writes the facts about the program's machine `m₀` into the
header (`Books/Contracts/prover/world.py`): one declaration, `world_dispatch`,
holding the constant the call reads, the entry into the method, and each builtin
the programs call, since the kernel rebuilds `m₀` once per declaration that needs
it; then what the rules need from them, by lemmas proved once for any heap and
only instantiated (`TopConst.of_grownHeap`, `MethodEntry.of_frame`,
`IntBinop.of_grownHeap`, the array argument's specifications in
[`Worlds/ArrayArg.lean`](Worlds/ArrayArg.lean)). Object arguments live in a
smaller world, the machines whose heap also holds each argument's object at its
id, with the ids variables ([`Worlds/Placed.lean`](Worlds/Placed.lean)): a fact
of the larger world carries over (`IntBinop.mono`, `MethodEntry.mono`), calling a
method on an argument is one dispatch fact per class, evaluated with the receiver
at any id (`ref_dispatch`), and a field-reading method gets its specification
from `field_reader_spec`. Nothing in such a proof names an id, so it proves a
contract for every placement of its arguments. That specification
carries the caller's locals as its ghost (`LocalsAt`), which is how a program
reads its parameters again after a call; `holdsAt_of_triples_locals` gives each
program `LocalsAt` of its parameters to start from. A proof is then:

1. the method's `Spec`, from its body derived by `derive_triple`;
2. the contract's three programs, each derived by `derive_triple`, and
   `holdsAt_of_triples`.

After `derive_triple`, `logic_vc` ([`Tactic/LogicVc.lean`](Tactic/LogicVc.lean))
does the routine part of a verification condition: it reads parameters from
`LocalsAt`, meets a field reader's specification (`fields_reader_spec`) and
substitutes its answer, gives an operator's operands, continues in both cases of
a branch with its condition as a hypothesis, and closes the Integer fact left at
the end of each. Because every part is routine for Integer code over fields
without loops, the contract prover writes such proofs itself
(`Books/Contracts/prover/skeleton.py`).

| Proof of `Lists.add`'s contract | Check time |
|---|---|
| By running the programs in the kernel ([`add.proof`](../Contracts/prover/examples/add.proof)) | 10.1 s |
| Through the logic ([`Proved/ListsAdd.lean`](../Contracts/Proved/ListsAdd.lean)) | 4.3 s |

Times are `lake env lean` on the whole file the prover writes, header included,
the median of five runs; the header alone takes 2.3 s. Each step theorem of
the first takes 0.5 to 1.7 s, because the kernel reduces `m₀` again in each
declaration that runs the machine on it.

## Which rules proofs use

`#logic_uses thm` ([`Usage.lean`](Usage.lean)) lists the logic's theorems that a
proof refers to directly: the rules' backward lemmas, the bridge, the
specifications. The contract prover runs it when it accepts a typed proof and
keeps the list with the proof, so the rules accepted proofs use, and the general
lemmas they keep proving for themselves, can be counted.

## Adding a rule

A rule is a `Rule` value in a file under `Rules/`, with its soundness proof as
its `sem` field. To make it available:

1. list it in [`Registry.lean`](Registry.lean); its build checks the rule's axioms
   and that its name is new;
2. state it backwards in [`Tactic/Backward.lean`](Tactic/Backward.lean), tagged
   `@[triple_rule]`, so `derive_triple` applies it; if it needs a fact of the
   world, label the fact's definition `@[triple_fact]`.

The contract prover's agent then has it: its prompt lists the registry and the
`@[triple_rule]` lemmas, read from these two files each time
(`Books/Contracts/prover/logic.py`). A new world or builtin specification file is
added to [`ContractProofs.lean`](ContractProofs.lean).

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

## Changing a triple's world

[`WorldChange.lean`](WorldChange.lean) says when a triple proved in one world
holds in another, which is what putting a judgment into a larger program needs.
A triple assumes its world of the machine it starts from and guarantees it of
the machine it ends at, so the world is a conjunct of both its precondition and
its postcondition (`triple_world_iff`). A triple therefore does not carry over to
a weaker world, nor to a stronger one for free.

| Theorem | What it says |
|---|---|
| `triple_world_narrow` | A stronger world `W' ⊆ W`, if the triple also carries `W'` from start to end |
| `triple_world_union_excluded` | A larger world `W ∪ X`, if the precondition excludes `X` |
| `triple_world_frame` | If `e` ends at an extension of its start machine, for a relation `Ext`, any assertion that extensions keep (`Stable Ext F`) can be added to the world |
| `triple_world_union` | The worlds a triple holds in are closed under union |
| `weakestWorld_triple`, `weakestWorld_greatest` | So each `P`, `e`, `Q` has a largest world under inclusion, `weakestWorld`, the union of them all. It holds every machine outside `P` (`weakestWorld_of_not_pre`) |

The weakest world is a definition, not a procedure: deciding whether a machine
is in it decides whether `e` halts from it. What a derivation gives instead is a
world that can be written down, its side conditions about `W`: the static facts
(`IntBinop`, `Spec`, `TopConst`), which carry over to any stronger world (the
`.mono` lemmas of [`Worlds/ObjectArg.lean`](Worlds/ObjectArg.lean)), and the
rules' preservation premises, such as the local write's
`∀ m v, W m → W (m.setLocal x v)`, which are `triple_world_frame`'s stability
condition one rule at a time.

## The other files

| File | What it says |
|---|---|
| [`Finishes.lean`](Finishes.lean) | Runs to an answer point: one step, and composition under extra continuation frames (`Finishes.pushK`), which every compound rule's proof uses |
| [`Locals.lean`](Locals.lean) | Locals in assertions: reading and binding ignore what is in flight, and `FrameReady`, the frame shape under which a bound local reads back |
| [`World.lean`](World.lean) | Facts a world invariant provides to rules. `IntBinop W op f`: in every machine of `W`, sending `op` to two Integers is one step to `f x y`. `TopConst W n v`: `Object`'s constant `n` is `v` |
| [`Worlds/HeapWorld.lean`](Worlds/HeapWorld.lean) | `HeapWorld H₀`: machines whose heap is `H₀`'s objects, then any others. An `IntBinop` or `TopConst` fact for it is one statement about the heap `H₀` |
| [`ContractProofs.lean`](ContractProofs.lean) | What a contract proof imports: the registry, `derive_triple`, the bridge, the specifications and `#logic_uses` |
| [`Worlds/ObjectArg.lean`](Worlds/ObjectArg.lean) | Object arguments at the first free ids, `LocalsAt` and its lemmas, and `field_reader_spec`, a field reader's specification from its entry |
| [`Worlds/Placed.lean`](Worlds/Placed.lean) | Object arguments at any ids (`PlacedWorld`): dispatch on a receiver at a variable id (`invoke_ref_dispatch`, `ref_dispatch`), an argument's fields, and `entries_reader_spec`, a reader on several arguments whose ghost is the answer |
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
import `Books/Contracts/Denotation.lean`, the contract statement. [`PLAN.md`](PLAN.md) is the work still
ahead.
