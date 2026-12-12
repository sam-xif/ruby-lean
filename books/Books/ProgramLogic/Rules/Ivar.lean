import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes

/-!
# Instance variables

Reading `@x` is the instance variable `x` of the running frame's `self`, as the
type-soundness book reads it (`ivarOf`): its value if `self` is an object that has
it, `nil` otherwise. It takes one step and changes nothing.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- One step reads `@x`, in any machine about to evaluate it: the value `ivarOf`
    gives. -/
theorem step_ivar_of (M : Machine) (x : String) (h : M.ctl = .eval (.var .ivar x)) :
    Interp.stepFn M = .next (Interp.withCtl M (.value (ivarOf M.heap M.currentFrame.self x))) := by
  unfold Interp.stepFn
  rw [h]
  show Interp.evalExpr M (.var .ivar x) = _
  unfold Interp.evalExpr
  cases hs : M.currentFrame.self <;> simp only [ivarOf]
  case ref o =>
    show StepResult.next (Interp.withCtl _
      (.value (((M.heap.get o).ivars.find? (·.1 == x)).map (·.2) |>.getD .nil))) = _
    cases (M.heap.get o).ivars.find? (·.1 == x) <;> rfl

theorem step_ivar (m : Machine) (x : String) :
    Interp.stepFn (evalIn m (.var .ivar x)) =
      .next (Interp.withCtl (evalIn m (.var .ivar x))
        (.value (ivarOf m.heap m.currentFrame.self x))) :=
  step_ivar_of _ x rfl

def ivar_read : Rule where
  name := "ivar_read"
  form J := ∀ W P Q x, (∀ m, P m → Q (ivarOf m.heap m.currentFrame.self x) m) →
    J W P (.var .ivar x) Q
  sem := by
    intro W P Q x h m hc hw hp
    exact ⟨_, _, Finishes.step rfl (step_ivar m x) (Finishes.here rfl), hc, rfl, hw, h _ hp⟩

end Books.ProgramLogic
