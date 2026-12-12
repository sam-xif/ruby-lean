import Books.ProgramLogic.Rule

/-!
# Structural rules

Rules that do not look at the expression: strengthening the precondition and
weakening the postcondition (`conseq`), taking an existential or a pure fact
out of the precondition (`exists_pre`, `pure_pre`), and adding the world to it
(`world_pre`), which every triple's start satisfies.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

def conseq : Rule where
  name := "conseq"
  form J := ∀ W P P' Q Q' e,
    (∀ m, P m → P' m) → J W P' e Q' → (∀ v m, Q' v m → Q v m) → J W P e Q
  sem := by
    intro W P P' Q Q' e hp h hq m hc hw hpm
    obtain ⟨v, m', hf, hc', hs', hw', hq'⟩ := h m hc hw (hp _ hpm)
    exact ⟨v, m', hf, hc', hs', hw', hq _ _ hq'⟩

def exists_pre : Rule where
  name := "exists_pre"
  form J := ∀ W (α : Type) (P : α → Assn) e Q,
    (∀ a, J W (P a) e Q) → J W (fun m => ∃ a, P a m) e Q
  sem := by
    intro W α P e Q h m hc hw ⟨a, hp⟩
    exact h a m hc hw hp

def pure_pre : Rule where
  name := "pure_pre"
  form J := ∀ W (φ : Prop) P e Q, (φ → J W P e Q) → J W (fun m => φ ∧ P m) e Q
  sem := by
    intro W φ P e Q h m hc hw ⟨hφ, hp⟩
    exact h hφ m hc hw hp

def world_pre : Rule where
  name := "world_pre"
  form J := ∀ W P e Q, J W (fun m => W m ∧ P m) e Q → J W P e Q
  sem := by
    intro W P e Q h m hc hw hp
    exact h m hc hw ⟨hw, hp⟩

end Books.ProgramLogic
