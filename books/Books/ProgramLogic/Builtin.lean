import Books.ProgramLogic.Spec

/-!
# Builtins that answer in one step

Most builtins are one transition: the dispatch computes the value, may change the
heap, and touches nothing else. `spec_of_step` turns that, for every machine of a
precondition, into a specification. Because the frames and the stack are
untouched, the postcondition can say the caller's frames are as they were, through
a ghost (`Spec.lean`), and so carry the caller's locals across the call.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- **A one-step builtin's specification.** If from every machine of the world with
    `pre`, the dispatch is one step to a value `v` and a heap `H` that keep the world
    and meet `post`, the method meets the specification `pre`, `post`. -/
theorem spec_of_step {W : Assn} {meth : String} {G : Type}
    {pre : G → Value → List Value → Assn} {post : G → Value → List Value → Post}
    (h : ∀ g (m : Machine) site r args, W (idle m) → pre g r args (idle m) →
      ∃ (v : Value) (H : Heap),
        Interp.invoke m r site meth args none [] = .next { m with ctl := .value v, heap := H } ∧
        W (idle { m with heap := H }) ∧ post g r args v (idle { m with heap := H })) :
    Spec W meth G pre post := by
  intro g m site r args hk hc hw hp
  obtain ⟨v, H, hinv, hw', hq⟩ := h g m site r args hw hp
  exact ⟨v, { m with ctl := .value v, heap := H }, ⟨_, hinv, Finishes.here (by
    simp [answerPoint, hk])⟩, hc, rfl, hw', hq⟩

end Books.ProgramLogic
