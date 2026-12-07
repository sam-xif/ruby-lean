import Books.TypeSoundness.Rules.Primitive.PrimitiveStep

/-! Integer equality can reverse into the argument's `==`. A name-free guard excludes
program-defined equality, so the primitive row may accept any argument type. -/

set_option autoImplicit false
set_option maxRecDepth 4000
namespace Checker.Soundness.Typed
open RubyCore Checker Checker.Soundness

theorem no_program_eq {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} (hm : StateOk κ Γ I m)
    (v : Value) (hfree : nameFreeN κ "==" = true := by rfl) : Builtins.hasProgramEq m.heap v = false := by
  unfold Builtins.hasProgramEq
  cases hl : lookup m.heap v "==" with
  | none => rfl
  | some p =>
    obtain ⟨owner, md⟩ := p
    cases hu : md.undefined with
    | true => simp [hu]
    | false =>
      rcases hm.exact.lookup hl hu with hp | hb | hf
      · simp [hp]
      · cases h : md.builtin <;> simp_all
      · rw [hfree] at hf; cases hf

theorem int_eq_defer {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} (hm : StateOk κ Γ I m)
    (x : Int) (v : Value) (hfree : nameFreeN κ "==" = true := by rfl) :
    Builtins.deferTwin? m.heap "Integer#==" (.int x) [v] = none := by
  simp [Builtins.deferTwin?, Builtins.reprDefer?, Builtins.coerceDefer?,
    Builtins.toAryDefer?, Builtins.strCmpDefer?, Builtins.strCmpTwin?, Builtins.keyHashDefer?, Builtins.rubyHashKey,
    Builtins.num?, no_program_eq hm v hfree]

theorem int_eq_step {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} (hm : StateOk κ Γ I m)
    (hk : m.kont = []) (x : Int) (v : Value) :
    StepSpec m Γ .bool (builtinStep (Builtins.run "Integer#==" (.int x) [v] m)) κ I := by
  rw [Builtins.run]
  split
  · trivial
  · split
    · trivial
    · change StepSpec m Γ .bool
        (.next (Interp.withCtl m (.value (.bool (valueEq m.heap (.int x) v))))) κ I
      exact stepSpec_value hm hk (by simp [denM, isBoolV])
  all_goals intro o h; cases h

theorem sym_eq_defer {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} (hm : StateOk κ Γ I m)
    (x : String) (v : Value) (hfree : nameFreeN κ "==" = true := by rfl) :
    Builtins.deferTwin? m.heap "Symbol#==" (.sym x) [v] = none := by
  simp [Builtins.deferTwin?, Builtins.reprDefer?, Builtins.coerceDefer?,
    Builtins.toAryDefer?, Builtins.strCmpDefer?, Builtins.strCmpTwin?, Builtins.keyHashDefer?, Builtins.rubyHashKey,
    Builtins.num?, show Builtins.coerceTwin? "Symbol#==" = none from rfl]

theorem sym_eq_step {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} (hm : StateOk κ Γ I m)
    (hk : m.kont = []) (x : String) (v : Value) :
    StepSpec m Γ .bool (builtinStep (Builtins.run "Symbol#==" (.sym x) [v] m)) κ I := by
  have he : Builtins.runObjects "Symbol#==" (.sym x) [v] m =
      .ok (.bool ((Value.sym x).identEq v)) m := rfl
  simp only [Builtins.run]
  repeat' split
  all_goals first | trivial | (rw [he]; exact stepSpec_value hm hk (by simp [denM, isBoolV]))

#print axioms sym_eq_step
#print axioms int_eq_step
end Checker.Soundness.Typed
