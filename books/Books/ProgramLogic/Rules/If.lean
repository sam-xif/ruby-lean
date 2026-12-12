import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes

/-!
# Conditionals

`if c then t else e end` evaluates `c`, then the branch its truthiness picks. The
branches start from "`c`'s postcondition held of a truthy (or falsy) value".
Without an `else`, a falsy condition is `nil`.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- The precondition of a branch: the condition's postcondition, for a value of
    the given truthiness. -/
def Branch (Q : Post) (b : Bool) : Assn := fun m => ∃ v, Q v m ∧ v.truthy = b

theorem catchFree_ifK (t : Expr) (e : Option Expr) : CatchFree [Kont.ifK t e] := by
  intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl

theorem ifK_true {m : Machine} {v : Value} {t : Expr} {e : Option Expr}
    (h : v.truthy = true) :
    Interp.stepFn (deliverA (.val v) m [.ifK t e]) = .next (resume m t) := by
  simp [Interp.stepFn, deliverA, Answer.ctl, Interp.applyKont, h, Interp.withCtl, resume]

theorem ifK_false {m : Machine} {v : Value} {t e : Expr} (h : v.truthy = false) :
    Interp.stepFn (deliverA (.val v) m [.ifK t (some e)]) = .next (resume m e) := by
  simp [Interp.stepFn, deliverA, Answer.ctl, Interp.applyKont, h, Interp.withCtl, resume]

theorem ifK_none {m : Machine} {v : Value} {t : Expr} (h : v.truthy = false) :
    Interp.stepFn (deliverA (.val v) m [.ifK t none]) =
      .next { m with ctl := .value .nil, kont := [] } := by
  simp [Interp.stepFn, deliverA, Answer.ctl, Interp.applyKont, h, Interp.withCtl]

def if_else : Rule where
  name := "if_else"
  form J := ∀ W P C Q c t e,
    J W P c C → J W (Branch C true) t Q → J W (Branch C false) e Q →
    J W P (.if' c t (some e)) Q
  sem := by
    intro W P C Q c t e hc' ht he m hc hw hp
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hq₁⟩ := hc' m hc hw hp
    have hstep : Interp.stepFn (resume m (.if' c t (some e))) =
        .next (pushK [.ifK t (some e)] (resume m c)) := rfl
    cases hv : v.truthy with
    | true =>
      obtain ⟨w, m₂, f₂, hc₂, hs₂, hw₂, hq₂⟩ := ht (idle m₁) hc₁ hw₁ ⟨v, hq₁, hv⟩
      exact ⟨w, m₂, Finishes.step rfl hstep
        (Finishes.pushK _ (catchFree_ifK _ _) hc f₁ hc₁ (Finishes.step rfl (ifK_true hv) f₂)),
        hc₂, hs₂.trans hs₁, hw₂, hq₂⟩
    | false =>
      obtain ⟨w, m₂, f₂, hc₂, hs₂, hw₂, hq₂⟩ := he (idle m₁) hc₁ hw₁ ⟨v, hq₁, hv⟩
      exact ⟨w, m₂, Finishes.step rfl hstep
        (Finishes.pushK _ (catchFree_ifK _ _) hc f₁ hc₁ (Finishes.step rfl (ifK_false hv) f₂)),
        hc₂, hs₂.trans hs₁, hw₂, hq₂⟩

def if_then : Rule where
  name := "if_then"
  form J := ∀ W P C Q c t,
    J W P c C → J W (Branch C true) t Q → (∀ m, Branch C false m → Q .nil m) →
    J W P (.if' c t none) Q
  sem := by
    intro W P C Q c t hc' ht hn m hc hw hp
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hq₁⟩ := hc' m hc hw hp
    have hstep : Interp.stepFn (resume m (.if' c t none)) =
        .next (pushK [.ifK t none] (resume m c)) := rfl
    cases hv : v.truthy with
    | true =>
      obtain ⟨w, m₂, f₂, hc₂, hs₂, hw₂, hq₂⟩ := ht (idle m₁) hc₁ hw₁ ⟨v, hq₁, hv⟩
      exact ⟨w, m₂, Finishes.step rfl hstep
        (Finishes.pushK _ (catchFree_ifK _ _) hc f₁ hc₁ (Finishes.step rfl (ifK_true hv) f₂)),
        hc₂, hs₂.trans hs₁, hw₂, hq₂⟩
    | false =>
      exact ⟨.nil, _, Finishes.step rfl hstep
        (Finishes.pushK _ (catchFree_ifK _ _) hc f₁ hc₁
          (Finishes.step rfl (ifK_none hv) (Finishes.here rfl))),
        hc₁, hs₁, hw₁, hn _ ⟨v, hq₁, hv⟩⟩

end Books.ProgramLogic
