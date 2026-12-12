import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes
import Books.ProgramLogic.Rules.IntOp

/-!
# Argument lists

A call evaluates its arguments left to right. `ArgsJ J W P es Q` says that, by the
judgment `J`, evaluating the arguments `es` from `P` gives values `vs` with `Q vs`:
one premise `J` per argument, each one's postcondition the next one's precondition.
A rule for a call takes an `ArgsJ` premise, so one rule covers every number of
arguments.

Every argument must be plain (`PlainArg`): a splat, keyword arguments or `...`
take another path.

`ArgsJ.run` is the semantics: started at the first argument, the evaluation
reaches the dispatch, `invoke`, with the values `vs`, in a machine of `Q vs`.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- Evaluating the arguments `es` from `P` gives values `vs` with `Q vs`. -/
inductive ArgsJ (J : Judge) (W : Assn) : Assn → List Expr → (List Value → Assn) → Prop
  | nil {P : Assn} {Q : List Value → Assn} : (∀ m, P m → Q [] m) → ArgsJ J W P [] Q
  | cons {P : Assn} {A : Post} {e : Expr} {es : List Expr} {Q : List Value → Assn} :
      PlainArg e → J W P e A → (∀ v, ArgsJ J W (A v) es (fun vs => Q (v :: vs))) →
      ArgsJ J W P (e :: es) Q

theorem ArgsJ.mono {J₁ J₂ : Judge} (hJ : ∀ W P e Q, J₁ W P e Q → J₂ W P e Q) {W : Assn} :
    ∀ {P es Q}, ArgsJ J₁ W P es Q → ArgsJ J₂ W P es Q
  | _, _, _, .nil h => .nil h
  | _, _, _, .cons he h hs => .cons he (hJ _ _ _ _ h) (fun v => (hs v).mono hJ)

/-- **The arguments run.** From a machine of `P` with an empty continuation, the
    arguments evaluate to values `vs` of `Q vs`, at `m'`; and the dispatch `invoke`
    on `m'` with those values, after the ones already evaluated (`acc`), finishes
    where the whole argument evaluation does. -/
theorem ArgsJ.run {W : Assn} (recv : Value) (site : SendSite) (op : String) :
    ∀ {P : Assn} {es : List Expr} {Q : List Value → Assn}, ArgsJ Triple W P es Q →
    ∀ (m : Machine) (acc : List Value), m.kont = [] → RootClean m → W (idle m) → P (idle m) →
    ∃ vs m', m'.kont = [] ∧ RootClean m' ∧ m'.stack = m.stack ∧ W (idle m') ∧
      Q vs (idle m') ∧
      ∀ a mf, StepFinishes (Interp.invoke m' recv site op (acc ++ vs) none []) a mf →
        StepFinishes (Interp.startArgs m recv site op acc es .none) a mf
  | _, _, _, .nil h, m, acc, hk, hc, hw, hp =>
    ⟨[], m, hk, hc, rfl, hw, h _ hp, fun a mf hf => by simpa [Interp.startArgs, Interp.finishSend] using hf⟩
  | _, _, _, .cons (e := e) (es := es) he h hs, m, acc, hk, hc, hw, hp => by
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hA⟩ := h m hc hw hp
    obtain ⟨vs, m', hk', hc', hs', hw', hq, hrun⟩ :=
      ArgsJ.run recv site op (hs v) { m₁ with ctl := .value v, kont := [] } (acc ++ [v]) rfl
        hc₁ hw₁ hA
    refine ⟨v :: vs, m', hk', hc', hs'.trans hs₁, hw', hq, fun a mf hf => ?_⟩
    obtain ⟨m₂, e₂, f₂⟩ := hrun a mf (by simpa using hf)
    refine ⟨pushK [.argsK recv site op acc es .none] (evalIn m e), ?_, ?_⟩
    · rw [startArgs_plain _ _ _ _ _ e es _ he]
      simp [pushK, evalIn, hk]
    · refine Finishes.pushK [.argsK recv site op acc es .none] (catchFree_argsK _ _ _ _ _ _)
        hc f₁ hc₁ ?_
      have hap := f₁.answerPoint
      obtain ⟨hk₁, hv₁⟩ := answerPoint_val hap
      refine Finishes.step (m₁ := m₂) ?_ ?_ f₂
      · simp [deliverA, answerPoint]
      · rw [← e₂]; rfl

end Books.ProgramLogic
