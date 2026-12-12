import Books.ProgramLogic.Finishes

/-!
# Method specifications

`Spec W recv meth pre post` is what a caller knows about the method `meth` of the
receiver `recv`: called with arguments `args` from a machine of the world with
`pre args`, the dispatch finishes with a value `v`, back in the caller's frame, in a
machine of the world with `post args v`.

It is stated about the dispatch, `invoke`, that a send reaches once its receiver and
arguments are values, so it says nothing about how the method is found: a builtin
and a method of the program meet the same statement. `spec_of_body`
(`Method.lean`) proves one for a method of the program from a triple for its body.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- **A method specification.** From any machine of the world with an empty
    continuation, calling `meth` on `recv` with `args` that meet `pre` finishes
    normally, with the caller's frame current again, and meets `post`. -/
def Spec (W : Assn) (recv : Value) (meth : String) (pre : List Value → Assn)
    (post : List Value → Post) : Prop :=
  ∀ (m : Machine) (site : SendSite) (args : List Value), m.kont = [] → RootClean m →
    W (idle m) → pre args (idle m) →
    ∃ v m', StepFinishes (Interp.invoke m recv site meth args none []) (.val v) m' ∧
      RootClean m' ∧ m'.stack = m.stack ∧ W (idle m') ∧ post args v (idle m')

end Books.ProgramLogic
