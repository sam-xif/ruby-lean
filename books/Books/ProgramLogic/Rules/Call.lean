import Books.ProgramLogic.Spec
import Books.ProgramLogic.Rules.Args

/-!
# Calls

`a.meth(e₁, …, eₙ)`, for a method with a specification `Spec W meth G pre post`:
evaluate the receiver `a` to `r`, then the arguments to `vs`; if `pre g r vs` holds
for some ghost `g`, the call returns a `w` with `post g r vs w`.

The postcondition `Q` must follow from `post`, and from the stack being the
caller's again: the rest of what the caller knew is not carried across the call.
A specification that keeps the caller's frames, or part of the heap, says so in its
`post` (through its ghost).
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

def method_call : Rule where
  name := "method_call"
  form J := ∀ W P (A : Post) (B : Value → List Value → Assn) Q a meth es (G : Type)
    (pre : G → Value → List Value → Assn) (post : G → Value → List Value → Post),
    Spec W meth G pre post → J W P a A → (∀ v, ArgsJ J W (A v) es (B v)) →
    (∀ v vs m, B v vs m →
      ∃ g, pre g v vs m ∧ ∀ w m', m'.stack = m.stack → post g v vs w m' → Q w m') →
    J W P (.send (some a) meth es none) Q
  sem := by
    intro W P A B Q a meth es G pre post hspec ha hes hq m hc hw hp
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hA⟩ := ha m hc hw hp
    obtain ⟨vs, m', hk', hc', hs', hw', hB, hrun⟩ :=
      ArgsJ.run v (siteOf a) meth (hes v) { m₁ with ctl := .value v, kont := [] } [] rfl hc₁
        hw₁ hA
    obtain ⟨g, hpre, hpost⟩ := hq _ _ _ hB
    obtain ⟨w, mf, hcall, hcf, hsf, hwf, hqf⟩ := hspec g m' (siteOf a) v vs hk' hc' hw' hpre
    obtain ⟨m₂, e₂, f₂⟩ := hrun _ _ (by simpa using hcall)
    refine ⟨w, mf, ?_, hcf, hsf.trans (hs'.trans hs₁), hwf, hpost _ _ hsf hqf⟩
    refine Finishes.step rfl (send_step m a meth es) ?_
    refine Finishes.pushK _ (catchFree_recvK _ _ _ _) hc f₁ hc₁ ?_
    refine Finishes.step (m₁ := m₂) ?_ ?_ f₂
    · simp [deliverA, answerPoint]
    · rw [← e₂]; rfl

end Books.ProgramLogic
