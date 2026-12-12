import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes
import Books.ProgramLogic.World

/-!
# Constants

A constant read at the top level, where the only lexical scope is `Object`
(`TopLevel`): if the world gives `Object` the constant `n` with value `v`
(`TopConst W n v`), reading `n` is `v`, in one step that changes nothing else.

Inside a class or method body the lexical scopes are that body's, and another rule
is needed.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- The current frame's only lexical scope is `Object`: the top level of a program. -/
def TopLevel (m : Machine) : Prop := m.currentFrame.cref = [Boot.objectId]

theorem const_step (m : Machine) (n : String) (v : Value)
    (hcref : m.currentFrame.cref = [Boot.objectId])
    (hv : constOwn m.heap Boot.objectId n = some v) :
    Interp.stepFn (resume m (.const n)) = .next { m with ctl := .value v, kont := [] } := by
  have hl : Interp.lexicalConstant (resume m (.const n)) n = some v := by
    simp [Interp.lexicalConstant, hcref, resume, hv, List.firstM]
  show (match Interp.lexicalConstant (resume m (.const n)) n with
    | some v => _ | none => _) = _
  rw [hl]; rfl

def const_top : Rule where
  name := "const_top"
  form J := ∀ W P Q n v, TopConst W n v → (∀ m, P m → TopLevel m ∧ Q v m) →
    J W P (.const n) Q
  sem := by
    intro W P Q n v hn h m hc hw hp
    obtain ⟨htop, hq⟩ := h _ hp
    refine ⟨v, _, Finishes.step rfl (const_step m n v htop (hn m hw)) (Finishes.here rfl), hc,
      rfl, hw, hq⟩

end Books.ProgramLogic
