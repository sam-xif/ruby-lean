import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes

/-!
# Sequencing

Three rules cover a `seq` of any length:

* `seq_nil`: `()` is `nil`;
* `seq_one`: `(e)` is `e`;
* `seq_cons`: `(e; e'; …)` is `e`, then `(e'; …)`.

A non-final statement runs under `seqK rest`, and `seqK_finishes` says running the
rest of the statements from there is running `seq rest` itself.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

theorem catchFree_seqK (rest : List Expr) : CatchFree [Kont.seqK rest] := by
  intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl

/-- The statements after the first, run from the continuation `seqK`, behave as
    the `seq` of them. -/
theorem seqK_finishes {m m₂ : Machine} {v w : Value} {e : Expr} {rest : List Expr}
    (hc : RootClean m) (hc₂ : RootClean m₂)
    (h : Finishes (evalIn m (.seq (e :: rest))) (.val w) m₂) :
    Finishes (deliverA (.val v) m [.seqK (e :: rest)]) (.val w) m₂ := by
  cases rest with
  | nil =>
    have h₁ := Finishes.unstep (m₁ := evalIn m e) rfl rfl h
    refine Finishes.step (m₁ := pushK [.seqK []] (evalIn m e)) rfl rfl ?_
    refine Finishes.pushK _ (catchFree_seqK _) hc h₁ hc₂ ?_
    have hap := h₁.answerPoint
    refine Finishes.step (m₁ := deliverA (.val w) m₂ []) rfl rfl ?_
    rw [deliverA_nil_self hap]
    exact Finishes.here hap
  | cons e' rest =>
    exact Finishes.step rfl rfl (Finishes.unstep rfl rfl h)

def seq_nil : Rule where
  name := "seq_nil"
  form J := ∀ W P Q, (∀ m, P m → Q .nil m) → J W P (.seq []) Q
  sem := by
    intro W P Q h m hc hw hp
    exact ⟨.nil, _, Finishes.step rfl rfl (Finishes.here rfl), hc, rfl, hw, h _ hp⟩

def seq_one : Rule where
  name := "seq_one"
  form J := ∀ W P Q e, J W P e Q → J W P (.seq [e]) Q
  sem := by
    intro W P Q e h m hc hw hp
    obtain ⟨v, m', hf, hc', hs', hw', hq⟩ := h m hc hw hp
    exact ⟨v, m', Finishes.step rfl rfl hf, hc', hs', hw', hq⟩

def seq_cons : Rule where
  name := "seq_cons"
  form J := ∀ W P Q R e e' rest,
    J W P e (fun _ => Q) → J W Q (.seq (e' :: rest)) R → J W P (.seq (e :: e' :: rest)) R
  sem := by
    intro W P Q R e e' rest h₁ h₂ m hc hw hp
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hq₁⟩ := h₁ m hc hw hp
    obtain ⟨w, m₂, f₂, hc₂, hs₂, hw₂, hr₂⟩ := h₂ (idle m₁) hc₁ hw₁ hq₁
    refine ⟨w, m₂, ?_, hc₂, hs₂.trans hs₁, hw₂, hr₂⟩
    refine Finishes.step (m₁ := pushK [.seqK (e' :: rest)] (evalIn m e)) rfl rfl ?_
    exact Finishes.pushK _ (catchFree_seqK _) hc f₁ hc₁ (seqK_finishes hc₁ hc₂ f₂)

end Books.ProgramLogic
