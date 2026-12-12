import Books.TypeSoundness.Conformance.Core.Answer

/-!
# Hoare triples over the model

`Triple W P e Q` is total correctness for one expression of the model's `Expr`:
from any machine satisfying `P`, evaluating `e` reaches a value, and `Q` holds of
that value and the machine it leaves.

* The run is observed up to its first **answer point** (`answerPoint`): an empty
  continuation with a value or a jump in flight. `Finishes m a m'` says the run
  from `m` reaches answer `a` at machine `m'`.
* A triple promises a value answer. An expression that escapes (`return`,
  `break`, an exception) has no triple. `Finishes` is answer-based so that
  escapes can be given posts later without changing it.
* `RootClean` (no Enumerator fiber is running or retained) holds at both ends of
  every triple. It is what lets a run be composed with the continuation frames
  around it (`runA_pushK`), so every rule gets it and every rule keeps it.
* The frame stack is the same at both ends: an expression that finishes normally
  pops every frame it pushed. A method call relies on this to return to its
  caller's frame.
* Assertions read the machine with nothing in flight (`idle`): `W` and `P` are
  asked of the machine a triple starts from, and `W` and `Q` of the machine it
  leaves, each with its control and continuation cleared. So a literal's rule is `P ⊢ Q v`, not a
  statement about control words.
* `W` is the world invariant: what a rule may assume of every machine, such as
  "`Integer#+` is the builtin". It is a parameter, so a rule does not depend on
  one program. Rules that change the machine say, as a premise, that their change
  keeps `W`.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- An assertion about a machine. -/
abbrev Assn := Machine → Prop

/-- A postcondition: about the value an expression produced and the machine it left. -/
abbrev Post := Value → Machine → Prop

/-- Start evaluating `e` in machine `m`, with nothing waiting for its value.
    The same as `Books.Contracts.resume`, named apart so that a contract file can
    open both. -/
def evalIn (m : Machine) (e : Expr) : Machine := { m with ctl := .eval e, kont := [] }

/-- The machine with nothing in flight: what assertions read. -/
def idle (m : Machine) : Machine := { m with ctl := .value .nil, kont := [] }

/-- The run from `m` reaches its first answer point, with answer `a`, at `m'`. -/
def Finishes (m : Machine) (a : Answer) (m' : Machine) : Prop :=
  ∃ fuel rest, runA fuel m = .ans a m' rest

/-- **The triple.** Total correctness of `e`, under world invariant `W`. -/
def Triple (W P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ m, RootClean m → W (idle m) → P (idle m) →
    ∃ v m', Finishes (evalIn m e) (.val v) m' ∧ RootClean m' ∧ m'.stack = m.stack ∧
      W (idle m') ∧ Q v (idle m')

end Books.ProgramLogic
