import Books.ProgramLogic.Finishes

/-!
# Method specifications

`Spec W meth G pre post` is what a caller knows about the method `meth`: called on
a receiver `r` with arguments `args` from a machine of the world with
`pre g r args`, the dispatch finishes with a value `v`, back in the caller's frame,
in a machine of the world with `post g r args v`.

`g : G` is a *ghost*: a value the specification is stated for, which ties the
postcondition to the precondition. A method that pushes onto an array takes the
array's elements as its ghost, so its postcondition can say they gained one; one that
changes nothing takes the machine's heap and frames, so its postcondition can say
they are the same. A specification without one takes `G := Unit`.

It is stated about the dispatch, `invoke`, that a send reaches once its receiver and
arguments are values, so it says nothing about how the method is found: a builtin
and a method of the program meet the same statement. `spec_of_body`
(`Method.lean`) proves one for a method of the program from a triple for its body,
and `spec_of_step` (`Builtin.lean`) one for a builtin that answers in one step.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- **A method specification.** For every ghost `g`, from any machine of the world
    with an empty continuation, calling `meth` on `r` with `args`, where
    `pre g r args` holds, finishes normally, with the caller's frame current again,
    and `post g r args` holds of the value and the machine. -/
def Spec (W : Assn) (meth : String) (G : Type) (pre : G → Value → List Value → Assn)
    (post : G → Value → List Value → Post) : Prop :=
  ∀ (g : G) (m : Machine) (site : SendSite) (r : Value) (args : List Value), m.kont = [] →
    RootClean m → W (idle m) → pre g r args (idle m) →
    ∃ v m', StepFinishes (Interp.invoke m r site meth args none []) (.val v) m' ∧
      RootClean m' ∧ m'.stack = m.stack ∧ W (idle m') ∧ post g r args v (idle m')

end Books.ProgramLogic
