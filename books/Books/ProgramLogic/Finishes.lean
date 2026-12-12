import Books.ProgramLogic.Triple
import Books.TypeSoundness.Conformance.Core.SafeKont
import Books.Lib.Exec

/-!
# Runs to an answer point

The facts about `Finishes` that the rules' soundness proofs are built from:

* `Finishes.here`, `Finishes.step` and `Finishes.unstep`: a run that is at its
  answer point, and one that takes an ordinary step first;
* `Finishes.pushK`: a run under extra continuation frames is the run alone, then
  its value delivered to those frames. This is what makes the rules compositional;
* `StepFinishes`: a step's result finishes, for a step such as a dispatch that is
  given as a function returning a `StepResult`;
* `Finishes.returns`: a value answer is a normal termination, `Books.Returns`.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

theorem answerPoint_val {m : Machine} {v : Value} (h : answerPoint m = some (.val v)) :
    m.kont = [] ∧ m.ctl = .value v := by
  unfold answerPoint at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem Finishes.here {m : Machine} {a : Answer} (h : answerPoint m = some a) :
    Finishes m a m :=
  ⟨0, 0, runA_ans h 0⟩

theorem Finishes.step {m m₁ m' : Machine} {a : Answer} (hap : answerPoint m = none)
    (hs : Interp.stepFn m = .next m₁) (h : Finishes m₁ a m') : Finishes m a m' := by
  obtain ⟨f, r, h⟩ := h
  exact ⟨f + 1, r, by rw [runA_succ hap]; simp [hs, h]⟩

theorem Finishes.unstep {m m₁ m' : Machine} {a : Answer} (hap : answerPoint m = none)
    (hs : Interp.stepFn m = .next m₁) (h : Finishes m a m') : Finishes m₁ a m' := by
  obtain ⟨f, r, e⟩ := h
  cases f with
  | zero => rw [runA_zero hap] at e; cases e
  | succ f => rw [runA_succ hap] at e; simp only [hs] at e; exact ⟨f, r, e⟩

theorem Finishes.answerPoint {m m' : Machine} {a : Answer} (h : Finishes m a m') :
    answerPoint m' = some a :=
  let ⟨f, r, e⟩ := h; answerPoint_of_ans f m a m' r e

/-- **Composition.** Run `m` to a value under the frames `K`: first `m` alone, then
    the value handed to `K`. -/
theorem Finishes.pushK (K : List Kont) (hK : CatchFree K) {m m₁ m₂ : Machine} {v : Value}
    {a : Answer} (hm : RootClean m) (h₁ : Finishes m (.val v) m₁) (hc₁ : RootClean m₁)
    (h₂ : Finishes (deliverA (.val v) m₁ K) a m₂) : Finishes (pushK K m) a m₂ := by
  obtain ⟨f₁, r₁, e₁⟩ := h₁
  obtain ⟨f₂, r₂, e₂⟩ := h₂
  have e₁' := runA_add f₁ m _ m₁ r₁ e₁ f₂
  have e₂' := runA_add f₂ _ a m₂ r₂ e₂ r₁
  rw [Nat.add_comm f₂ r₁] at e₂'
  refine ⟨f₁ + f₂, r₂ + r₁, ?_⟩
  rw [runA_pushK K hK (f₁ + f₂) m hm (fun a n rest h => by rw [e₁'] at h; cases h; exact hc₁),
    e₁']
  exact e₂'

/-- A step that answers `a` at `m'`: the machine it steps to finishes there. -/
def StepFinishes (r : RubyCore.StepResult) (a : Answer) (m' : Machine) : Prop :=
  ∃ m₁, r = .next m₁ ∧ Finishes m₁ a m'

/-- A value answer reached from an empty continuation is a normal termination. -/
theorem Finishes.returns {m m' : Machine} {v : Value} (h : Finishes m (.val v) m') :
    Returns m v m' := by
  obtain ⟨f, r, e⟩ := h
  have hap := answerPoint_of_ans f m _ m' r e
  obtain ⟨hk, hc⟩ := answerPoint_val hap
  refine ⟨f + 1, ?_⟩
  rw [run_eq_out_nil, runA_add f m _ m' r e 1]
  simp only [ARes.out, deliverA_nil_self hap, Interp.run, Interp.stepFn, hc, Interp.applyKont,
    hk]

/-- The conclusion of a triple, as a normal termination. -/
theorem Triple.returns {W P : Assn} {e : Expr} {Q : Post} (h : Triple W P e Q) {m : Machine}
    (hc : RootClean m) (hw : W (idle m)) (hp : P (idle m)) :
    ∃ v m', Returns (evalIn m e) v m' ∧ W (idle m') ∧ Q v (idle m') :=
  let ⟨v, m', hf, _, _, hw', hq⟩ := h m hc hw hp
  ⟨v, m', hf.returns, hw', hq⟩

end Books.ProgramLogic
