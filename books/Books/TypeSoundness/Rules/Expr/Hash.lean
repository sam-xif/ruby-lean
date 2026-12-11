import Books.TypeSoundness.Rules.Expr.Array

/-! Hash pairs evaluate key, value, then the next pair; duplicate keys keep their first
position and their last value. First-order framing retains evaluated keys and values. -/
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Checker.Soundness.Typed
open RubyCore Checker Checker.Soundness

inductive SemPairsCtxA : Ctx → Env → Ty → List (Checker.Expr × Checker.Expr) →
    List Ty → List Ty → Ctx → Env → Ty → Prop
  | nil {κ : Ctx} {Γ : Env} {I : Ty} : SemPairsCtxA κ Γ I [] [] [] κ Γ I
  | cons {κ κk κv κ' : Ctx} {Γ Γk Γv Γ' : Env} {I Ik Iv I' σ τ : Ty}
      {k v : Checker.Expr} {ps : List (Checker.Expr × Checker.Expr)} {ks vs : List Ty} :
      SemSafeCtxA κ Γ I k σ κk Γk Ik → SemSafeCtxA κk Γk Ik v τ κv Γv Iv →
      SemPairsCtxA κv Γv Iv ps ks vs κ' Γ' I' →
      SemPairsCtxA κ Γ I ((k, v) :: ps) (σ :: ks) (τ :: vs) κ' Γ' I'

inductive SemPairsA : Env → List (Checker.Expr × Checker.Expr) → List Ty → List Ty → Env → Prop
  | nil {Γ : Env} : SemPairsA Γ [] [] [] Γ
  | cons {Γ Γk Γv Γ' : Env} {k v : Checker.Expr} {ps : List (Checker.Expr × Checker.Expr)}
      {σ τ : Ty} {ks vs : List Ty} :
      SemSafeA Γ k σ Γk → SemSafeA Γk v τ Γv → SemPairsA Γv ps ks vs Γ' →
      SemPairsA Γ ((k, v) :: ps) (σ :: ks) (τ :: vs) Γ'

theorem SemPairsA.context {Γ Γ' : Env} {ps : List (Checker.Expr × Checker.Expr)} {ks vs : List Ty}
    (h : SemPairsA Γ ps ks vs Γ') : SemPairsCtxA ctx0 Γ .ivar0 ps ks vs ctx0 Γ' .ivar0 := by
  induction h with
  | nil => exact .nil
  | cons hk hv _ ih => exact .cons (semSafeA_iff_context.mp hk) (semSafeA_iff_context.mp hv) ih

private def PairsDen (m : Machine) (σ τ : Ty) (acc : List (Value × Value)) : Prop :=
  ∀ p ∈ acc, denM σ m p.1 ∧ denM τ m p.2

private theorem PairsDen.framed {m n : Machine} {σ τ : Ty} {acc : List (Value × Value)}
    (hd : PairsDen m σ τ acc) (hf : Framed m n)
    (hk : FirstOrder σ = true) (hv : FirstOrder τ = true) : PairsDen n σ τ acc := by
  intro p hp
  exact ⟨hf.firstOrder σ hk _ (hd p hp).1, hf.firstOrder τ hv _ (hd p hp).2⟩

/-- A repeated key keeps its pair's key and takes the new value. -/
private theorem PairsDen.set {m : Machine} {σ τ : Ty} {acc : List (Value × Value)}
    {i : Nat} {v : Value} (ha : PairsDen m σ τ acc) (hi : i < acc.length) (hv : denM τ m v) :
    PairsDen m σ τ (acc.set i (acc[i]!.1, v)) := by
  have hmem : acc[i]! ∈ acc := by
    simpa only [getElem!_pos acc i hi] using List.getElem_mem hi
  intro p hp
  rcases List.mem_or_eq_of_mem_set hp with hp | hp
  · exact ha p hp
  · subst p; exact ⟨(ha _ hmem).1, hv⟩

private theorem PairsDen.append {m : Machine} {σ τ : Ty} {acc : List (Value × Value)}
    {k v : Value} (ha : PairsDen m σ τ acc) (hk : denM σ m k) (hv : denM τ m v) :
    PairsDen m σ τ (acc ++ [(k, v)]) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ha p hp
  · have hp := List.mem_singleton.mp hp
    subst p; exact ⟨hk, hv⟩

/-- **A String Hash key's copy has every first-order type the key has.** The copy `hashKey?`
stores and the key share their payload, class and (empty) instance variables, and neither
has a singleton class, so every probe a first-order type makes reads the same answer. -/
private theorem denM_strCopy {m : Machine} {a b : ObjId} {s : String}
    (hpa : (m.heap.get a).payload = .str s) (hpb : (m.heap.get b).payload = .str s)
    (hk : (m.heap.get a).klass = (m.heap.get b).klass)
    (hea : (m.heap.get a).eigen = none) (heb : (m.heap.get b).eigen = none)
    (hiv : (m.heap.get a).ivars = (m.heap.get b).ivars) (hb : b < m.heap.objs.size) :
    ∀ σ : Ty, FirstOrder σ = true → denM σ m (.ref a) → denM σ m (.ref b) := by
  have hcls : classOf m.heap (.ref a) = classOf m.heap (.ref b) := by
    simp only [classOf, hea, heb, hk]
  have hnc : ∀ n k, classNamed? m.heap n = some k → k ≠ a := by
    intro n k hn hka
    subst hka
    unfold classNamed? at hn
    split at hn
    · split at hn
      · rename_i hsome
        cases hn
        simp [Heap.classPayload?, hpa] at hsome
      · cases hn
    · cases hn
  have hivar : ivarOf m.heap (.ref a) = ivarOf m.heap (.ref b) := by
    funext x; simp only [ivarOf, hiv]
  intro σ
  induction σ with
  | cls n =>
    intro _ h
    rw [denM] at h ⊢
    simpa only [isAName, isA, hcls] using h
  | clsOf n =>
    intro _ h
    rw [denM] at h
    simp only [isClassRefNamed] at h
    split at h
    · rename_i k o hn hv
      cases hv
      exact absurd (beq_iff_eq.mp h) (hnc n k hn)
    · cases h
  | nilable τ ih =>
    intro hf h
    rw [denM] at h ⊢
    rcases h with h | h
    · simp [isNilV] at h
    · exact Or.inr (ih (by simpa [FirstOrder] using hf) h)
  | union σ τ ihσ ihτ =>
    intro hf h
    rw [denM] at h ⊢
    simp only [FirstOrder, Bool.and_eq_true] at hf
    rcases h with h | h
    · exact Or.inl (ihσ hf.1 h)
    · exact Or.inr (ihτ hf.2 h)
  | arrayOf e _ =>
    intro _ h
    rw [denM] at h
    obtain ⟨xs, hx, -⟩ := h
    simp [arrElems?, hpa] at hx
  | hashOf k w _ _ =>
    intro _ h
    rw [denM] at h
    obtain ⟨es, hx, -⟩ := h
    simp [hshEntries?, hpa] at hx
  | inst n I _ =>
    intro _ h
    rw [denM] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, hivar ▸ h2⟩
    unfold isExactInst at h1 ⊢
    cases hc : classNamed? m.heap n with
    | none => simp [hc] at h1
    | some k =>
      simp only [hc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 ⊢
      exact ⟨⟨hb, by simp [heb]⟩, hk ▸ h1.2⟩
  | sameAs _ τ ih =>
    intro hf h
    rw [denM] at h ⊢
    exact ih (by simpa [FirstOrder] using hf) h
  | _ =>
    intro hf h
    first
    | (simp [FirstOrder] at hf; done)
    | (rw [denM]; trivial)
    | (rw [denM] at h; simp [isIntV, isBoolV, isNilV, isSymV, isFltV] at h)

/-- **The key `hashKey?` stores** keeps the machine conforming and framed, moves nothing but
the heap, and has every first-order type the inserted key has. -/
private theorem hashKey?_ok {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} {h' : Heap} {σ : Ty}
    {k k' : Value} (hm : StateOk κ Γ I m) (hf : FirstOrder σ = true) (hk : denM σ m k)
    (h : Builtins.hashKey? m.heap k = some (k', h')) :
    StateOk κ Γ I { m with heap := h' } ∧ Framed m { m with heap := h' } ∧
      denM σ { m with heap := h' } k' := by
  unfold Builtins.hashKey? at h
  split at h
  · rename_i o
    dsimp only at h
    split at h
    · rename_i s hpay
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm, .refl m, hk⟩
      · split at h
        · cases h
        · rename_i hfz hev
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_true,
            Decidable.not_not] at hfz
          simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, ne_eq, Bool.not_eq_true',
            List.isEmpty_eq_false_iff, not_or, Decidable.not_not] at hev
          simp only [Heap.alloc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          let bin := (m.heap.get o).binary
          let obj : Object :=
            { klass := Boot.stringId, payload := .str s, frozen := true, binary := bin }
          have he : Ext m { m with heap := pushHeap m.heap obj } :=
            ext_push obj hm.sat hm.core.basicSelf (fun c => by simp [obj]) rfl rfl
              (by simpa [obj] using hm.core.stringBasic)
          refine ⟨StateOk_ext hm he
              (stringPayloadOk_push hm.stringPayload (fun _ => ⟨s, rfl⟩))
              (arrayPayloadOk_push hm.arrayPayload (by simp [obj]))
              (hashPayloadOk_push hm.hashPayload (by simp [obj])) rfl,
            Framed.of_ext he, ?_⟩
          have ho : o < m.heap.objs.size := by
            refine Nat.lt_of_not_le fun hge => ?_
            rw [get_oob m.heap hge] at hpay
            cases hpay
          have hd := denM_ext he hk
          refine denM_strCopy (m := { m with heap := pushHeap m.heap obj }) (s := s)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ hf hd
          · simpa only [pushHeap_get_lt m.heap obj ho] using hpay
          · simp only [pushHeap_get_self, obj]
          · simp only [pushHeap_get_lt m.heap obj ho, pushHeap_get_self, obj, hfz.2]
          · simp only [pushHeap_get_lt m.heap obj ho, hev.1]
          · simp only [pushHeap_get_self, obj]
          · simp only [pushHeap_get_lt m.heap obj ho, pushHeap_get_self, obj, hev.2]
          · simp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, .refl m, hk⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, .refl m, hk⟩

private theorem hash_alloc {κ : Ctx} {I : Ty} {Γ : Env} {m : Machine} {σ τ : Ty}
    (hm : StateOk κ Γ I m) (hk : m.kont = [])
    (acc : List (Value × Value)) (hd : PairsDen m σ τ acc) :
    StepSpec m Γ (.hashOf σ τ) (Interp.hashLitNext m acc []) κ I := by
  let obj : Object := { klass := Boot.hashId, payload := .hsh acc.toArray }
  let n : Machine := { m with heap := pushHeap m.heap obj }
  have he : Ext m n := ext_push obj hm.sat hm.core.basicSelf
    (fun c => by simp [obj]) rfl rfl hm.core.hashBasic
  have hn : StateOk κ Γ I n := StateOk_ext hm he
    (stringPayloadOk_push hm.stringPayload (by simp [obj, Boot.hashId, Boot.stringId]))
    (arrayPayloadOk_push hm.arrayPayload (by simp [obj]))
    (hashPayloadOk_push hm.hashPayload (by simp [obj, hashDefaultNilB])) rfl
  have hv : denM (.hashOf σ τ) n (.ref m.heap.objs.size) := by
    rw [denM]
    refine ⟨acc.toArray, ?_, ?_⟩
    · simp [hshEntries?, n, pushHeap_get_self, obj]
    · intro p hp
      have hp := hd p (by simpa using hp)
      exact ⟨denM_ext he hp.1, denM_ext he hp.2⟩
  have h := RunSpec.answer (a := .val (.ref m.heap.objs.size))
    (show ResultOk m Γ (.hashOf σ τ) _ n κ I from
      ⟨Framed.of_ext he, hv, fun _ hv => by cases hv; exact hn⟩)
  simpa only [StepSpec, Interp.hashLitNext, Builtins.allocHsh, Heap.alloc,
    n, obj, pushHeap, Interp.withCtl, deliverA, Answer.ctl, hk] using h

private theorem hash_spec {κ κ' : Ctx} {Γ Γ' : Env} {I I' : Ty}
    {ps : List (Checker.Expr × Checker.Expr)}
    {ks vs : List Ty} (hs : SemPairsCtxA κ Γ I ps ks vs κ' Γ' I') {σ τ : Ty}
    (hfk : FirstOrder σ = true) (hfv : FirstOrder τ = true)
    (htk : ∀ α ∈ ks, ∀ m v, denM α m v → denM σ m v)
    (htv : ∀ α ∈ vs, ∀ m v, denM α m v → denM τ m v)
    {m : Machine} (hm : StateOk κ Γ I m) (hk : m.kont = [])
    (acc : List (Value × Value)) (ha : PairsDen m σ τ acc) :
    StepSpec m Γ' (.hashOf σ τ) (Interp.hashLitNext m acc (toRubyPairs ps)) κ' I' := by
  induction hs generalizing m acc with
  | nil => exact hash_alloc hm hk acc ha
  | @cons κ κk κv κ' Γ Γk Γv Γ' I Ik Iv I' α β k v ps ks vs hkey hval hs ih =>
    simp only [toRubyPairs, Interp.hashLitNext, StepSpec, Interp.withKont, hk]
    change RunSpec m (pushK [.hshKeyK acc (toRuby v) (toRubyPairs ps)] (evalFrom m k))
      Γ' (.hashOf σ τ) κ' I'
    apply (hkey m hm).bindSpec hm.rootClean (by
      intro k h; simp only [List.mem_singleton] at h; subst h; rfl)
    intro ak n hn
    cases ak with
    | esc j =>
      apply RunSpec.step (by rfl)
        (show Interp.stepFn _ = .next (deliverA (.esc j) n []) from by cases j <;> rfl)
      exact RunSpec.answer ⟨hn.1, hn.2.1, fun _ hv => by cases hv⟩
    | val key =>
      have hkey : denM σ n key := htk α (by simp) n key hn.2.1
      have hacc := ha.framed hn.1 hfk hfv
      apply RunSpec.step (by rfl)
        (show Interp.stepFn _ =
          .next (pushK [.hshValK acc key (toRubyPairs ps)] (evalFrom n v)) from rfl)
      apply RunSpec.rebase ?_ hn.1
      apply (hval n (hn.2.2 key rfl)).bindSpec (hn.2.2 key rfl).rootClean (by
        intro k h; simp only [List.mem_singleton] at h; subst h; rfl)
      intro av o ho
      cases av with
      | esc j =>
        apply RunSpec.step (by rfl)
          (show Interp.stepFn _ = .next (deliverA (.esc j) o []) from by cases j <;> rfl)
        exact RunSpec.answer ⟨ho.1, ho.2.1, fun _ hv => by cases hv⟩
      | val val =>
        have hacc := hacc.framed ho.1 hfk hfv
        have hkeyo := ho.1.firstOrder σ hfk key hkey
        have hval := htv β (by simp) o val ho.2.1
        have hs : StateOk κv Γv Iv (deliverA (.val val) o []) := StateOk_deliverA (ho.2.2 val rfl)
        have hfr := Framed_reCtl o (Answer.ctl (.val val)) []
        have h : RunSpec (deliverA (.val val) o [])
            (deliverA (.val val) o [.hshValK acc key (toRubyPairs ps)]) Γ' (.hashOf σ τ) κ' I' := by
          apply RunSpec.of_stepSpec (by rfl)
          change StepSpec (deliverA (.val val) o []) Γ' (.hashOf σ τ)
            (if Builtins.complexEqualityImpure o.heap 100 key ||
                acc.any (fun (k, _) => Builtins.complexEqualityImpure o.heap 100 k) then
              .unsupported "Hash literal with effectful Complex key comparison"
             else
              match acc.findIdx? (fun (k', _) => valueEql o.heap k' key) with
              | some i => Interp.hashLitNext (deliverA (.val val) o [])
                  (acc.set i (acc[i]!.1, val)) (toRubyPairs ps)
              | none =>
                match Builtins.hashKey? o.heap key with
                | none => .unsupported Builtins.hashKeyDeclined
                | some (key, h) => Interp.hashLitNext { deliverA (.val val) o [] with heap := h }
                    (acc ++ [(key, val)]) (toRubyPairs ps))
            κ' I'
          split
          · trivial
          · split
            · rename_i i hi
              have hlt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hi).1
              exact ih (m := deliverA (.val val) o []) (fun α hα => htk α (by simp [hα]))
                (fun α hα => htv α (by simp [hα])) hs rfl _
                ((hacc.set hlt hval).framed hfr hfk hfv)
            · split
              · trivial
              · rename_i key' h' hkey'
                obtain ⟨hm', hfr', hd⟩ :=
                  hashKey?_ok (m := deliverA (.val val) o []) hs hfk
                    (hfr.firstOrder σ hfk key hkeyo) hkey'
                have hpd := ((hacc.framed hfr hfk hfv).framed hfr' hfk hfv).append hd
                  (hfr'.firstOrder τ hfv val (hfr.firstOrder τ hfv val hval))
                exact (ih (fun α hα => htk α (by simp [hα]))
                  (fun α hα => htv α (by simp [hα])) hm' rfl _ hpd).rebase hfr'
        exact h.rebase (ho.1.trans (Framed_reCtl _ _ _))

theorem SemSafeCtxA.hashLit {κ κ' : Ctx} {Γ Γ' : Env} {I I' : Ty}
    {ps : List (Checker.Expr × Checker.Expr)} {ks vs : List Ty}
    (hs : SemPairsCtxA κ Γ I ps ks vs κ' Γ' I') (hk : FirstOrder (elemTy ks) = true)
    (hv : FirstOrder (elemTy vs) = true) :
    SemSafeCtxA κ Γ I (.hash ps) (.hashOf (elemTy ks) (elemTy vs)) κ' Γ' I' := by
  intro m hm
  apply RunSpec.rebase (middle := evalFrom m (.hash ps)) ?_ (Framed_reCtl _ _ [])
  apply RunSpec.of_stepSpec (by rfl)
  have h := hash_spec (m := evalFrom m (.hash ps)) hs hk hv (fun _ ht _ _ hd => denM_elemTy ht hd)
    (fun _ ht _ _ hd => denM_elemTy ht hd) (StateOk_reCtl hm _ []) rfl [] (by simp [PairsDen])
  exact h

theorem SemA.hashLit {Γ Γ' : Env} {ps : List (Checker.Expr × Checker.Expr)} {ks vs : List Ty}
    (hs : SemPairsA Γ ps ks vs Γ') (hk : FirstOrder (elemTy ks) = true)
    (hv : FirstOrder (elemTy vs) = true) :
    SemSafeA Γ (.hash ps) (.hashOf (elemTy ks) (elemTy vs)) Γ' :=
  semSafeA_iff_context.mpr (SemSafeCtxA.hashLit hs.context hk hv)

theorem SemA.DJudgePairs.nil {Γ : Env} : SemPairsA Γ [] [] [] Γ := .nil

theorem SemA.DJudgePairs.cons {Γ Γk Γv Γ' : Env} {k v : Checker.Expr}
    {ps : List (Checker.Expr × Checker.Expr)} {σ τ : Ty} {ks vs : List Ty}
    (hk : SemSafeA Γ k σ Γk) (hv : SemSafeA Γk v τ Γv) (hs : SemPairsA Γv ps ks vs Γ') :
    SemPairsA Γ ((k, v) :: ps) (σ :: ks) (τ :: vs) Γ' := .cons hk hv hs

#print axioms SemSafeCtxA.hashLit
#print axioms SemA.hashLit

-- Runtime pin: duplicate keys keep the first position and the last value.
#guard match Interp.run 100 (evalFrom bootMachine
    (.hash [(.sym "a", .int 1), (.sym "b", .int 2), (.sym "a", .int 3)])) with
  | .value v m => match hshEntries? m.heap v with
    | some #[(.sym "a", .int 3), (.sym "b", .int 2)] => true
    | _ => false
  | _ => false

theorem SemSafeCtxA.DJudgePairs.nil {κ : Ctx} {Γ : Env} {I : Ty} :
    SemPairsCtxA κ Γ I [] [] [] κ Γ I := .nil

theorem SemSafeCtxA.DJudgePairs.cons {κ κk κv κ' : Ctx} {Γ Γk Γv Γ' : Env} {I Ik Iv I' σ τ : Ty}
    {k v : Expr} {ps : List (Expr × Expr)} {ks vs : List Ty}
    (hk : SemSafeCtxA κ Γ I k σ κk Γk Ik) (hv : SemSafeCtxA κk Γk Ik v τ κv Γv Iv)
    (hs : SemPairsCtxA κv Γv Iv ps ks vs κ' Γ' I') :
    SemPairsCtxA κ Γ I ((k, v) :: ps) (σ :: ks) (τ :: vs) κ' Γ' I' := .cons hk hv hs

end Checker.Soundness.Typed
