import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes
import Books.ProgramLogic.Locals

/-!
# Local variables

Reading a local is its value in the running frame (`Machine.getLocal`, which
follows captured frames). Assigning one evaluates the right-hand side, then binds
it (`Machine.setLocal`); the rule asks that binding keep the world invariant.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

theorem catchFree_asgnK (x : String) : CatchFree [Kont.asgnK .lvar x] := by
  intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl

def local_read : Rule where
  name := "local_read"
  form J := ∀ W P Q x, (∀ m, P m → Q (m.getLocal x) m) → J W P (.var .lvar x) Q
  sem := by
    intro W P Q x h m hc hw hp
    refine ⟨_, _, Finishes.step rfl rfl (Finishes.here rfl), hc, rfl, hw, ?_⟩
    have hq := h _ hp
    rw [getLocal_idle] at hq
    show Q ((resume m _).getLocal x) (idle m)
    rw [resume, getLocal_ctl]
    exact hq

def local_write : Rule where
  name := "local_write"
  form J := ∀ W P Q x e,
    (∀ m v, W m → W (m.setLocal x v)) →
    J W P e (fun v m => Q v (m.setLocal x v)) → J W P (.vasgn .lvar x e) Q
  sem := by
    intro W P Q x e hw' h m hc hw hp
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hq₁⟩ := h m hc hw hp
    refine ⟨v, { m₁.setLocal x v with ctl := .value v, kont := [] }, ?_, hc₁, hs₁, ?_, ?_⟩
    · refine Finishes.step (m₁ := pushK [.asgnK .lvar x] (resume m e)) rfl rfl ?_
      refine Finishes.pushK _ (catchFree_asgnK x) hc f₁ hc₁ ?_
      refine Finishes.step rfl ?_ (Finishes.here rfl)
      show StepResult.next (Interp.withCtl
        (({ m₁ with ctl := .value v, kont := [] } : Machine).setLocal x v) (.value v)) = _
      rw [setLocal_ctl]
      rfl
    · show W (idle (m₁.setLocal x v)); rw [idle_setLocal]; exact hw' _ v hw₁
    · show Q v (idle (m₁.setLocal x v)); rw [idle_setLocal]; exact hq₁

end Books.ProgramLogic
