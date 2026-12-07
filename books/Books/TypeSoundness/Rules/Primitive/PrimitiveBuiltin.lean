import Books.TypeSoundness.Rules.Primitive.PrimitiveAlloc
import Books.TypeSoundness.Rules.Primitive.PrimitiveEquality
import Books.TypeSoundness.Rules.Primitive.PrimitiveQueries
import Books.TypeSoundness.Rules.Expr.ArrayIndex
import Books.TypeSoundness.Rules.Expr.ArrayLength
import Books.TypeSoundness.Rules.Expr.HashIndex
import Books.TypeSoundness.Rules.Expr.HashKey
import Books.TypeSoundness.Rules.Expr.ArrayCompact
import Books.TypeSoundness.Rules.Expr.HashFetch
import Books.TypeSoundness.Rules.Expr.StringSplit
import Books.TypeSoundness.Rules.Expr.ArrayEnds
import Books.TypeSoundness.Rules.Expr.StringNullary
import Books.TypeSoundness.Rules.Expr.StringMatch

/-! Each `DPrim` row discharges against the interpreter and preserves conformance on values. -/

set_option autoImplicit false
set_option maxRecDepth 4000
namespace Checker.Soundness.Typed
open RubyCore Checker Checker.Soundness

inductive ArgsDen (m : Machine) : List Ty → List Value → Prop
  | nil : ArgsDen m [] []
  | cons {τ : Ty} {v : Value} {tys : List Ty} {vs : List Value} :
      denM τ m v → ArgsDen m tys vs → ArgsDen m (τ :: tys) (v :: vs)

private theorem int_value {m : Machine} {v : Value} (h : denM .int m v) :
    ∃ n, v = .int n := by cases v <;> simp_all [denM, isIntV]

private theorem bool_value {m : Machine} {v : Value} (h : denM .bool m v) :
    ∃ b, v = .bool b := by cases v <;> simp_all [denM, isBoolV]

private theorem sym_value {m : Machine} {v : Value} (h : denM .sym m v) :
    ∃ s, v = .sym s := by cases v <;> simp_all [denM, isSymV]

private theorem nil_value {m : Machine} {v : Value} (h : denM .nilT m v) :
    v = .nil := by cases v <;> simp_all [denM, isNilV]

theorem primitive_builtin {κ : Ctx} {I : Ty} {site : SendSite} {Γ : Env} {m : Machine}
    {recv : Value} {args : List Value}
    {σ τ : Ty} {tys : List Ty} {name : String} (hp : DPrim σ name tys τ)
    (hm : StateOk κ Γ I m) (hk : m.kont = []) (hr : denM σ m recv)
    (ha : ArgsDen m tys args) (hfree : nameFreeN κ name = true := by rfl)
    (hstring : σ = .cls "String" →
      isANoOk κ.wholeCls (["String", "Comparable"] ++ rootAncestors) = true := by intro; rfl) :
    StepSpec m Γ τ (Interp.invoke m recv site name args none []) κ I := by
  cases hp with
  | intAdd =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [invoke_int_add hm x y hfree]
    exact stepSpec_value hm hk (by simp [denM, isIntV])
  | intSub =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#-") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_sub_run]
    exact stepSpec_value hm hk (by simp [denM, isIntV])
  | intMul =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#*") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_mul_run]
    exact stepSpec_value hm hk (by simp [denM, isIntV])
  | intDiv =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#/") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by
        cases x with
        | ofNat n => cases n with
          | zero => rfl
          | succ n => cases n <;> rfl
        | negSucc n => rfl) (by rfl) hfree,
      int_div_run]
    split
    · exact stepSpec_zeroDiv hm hk _
    · exact stepSpec_value hm hk (by simp [denM, isIntV])
  | intLt =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#<") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_lt_run]
    exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | intGt =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#>") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_gt_run]
    exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | intToS =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    rw [primitive_invoke (bid := "Integer#to_s") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_to_s_run]
    exact stepSpec_string hm hk _ false
  | intEq =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    rw [primitive_invoke (bid := "Integer#==") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho)
      (int_eq_defer hm x v hfree) (by rfl) hfree]
    exact int_eq_step hm hk x v
  | intZero =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    rw [primitive_invoke (bid := "Integer#zero?") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_zero_run]
    exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | intLe =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#<=") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_le_run]
    exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | intGe =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#>=") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_ge_run]
    exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | nilEq =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain rfl := nil_value hr
    rw [primitive_invoke (bid := "Object#==") (k := Boot.nilClassId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      nil_eq_run]
    split
    · trivial
    · exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | strLength =>
    cases ha
    obtain ⟨o, s, rfl, hs⟩ := string_payload hm hr (hstring rfl)
    rw [primitive_invoke (bid := "String#length") (k := Boot.stringId) hm
      (by simp [primitiveMethods]) (string_class hm hr (hstring rfl)) (by rfl)
      (by intro k hk; cases hk; exact ⟨s, hs⟩) (by rfl) (by rfl) hfree, string_length_run]
    simp only [Builtins.runStrings, Builtins.strPayload?, hs]
    exact stepSpec_value hm hk (by simp [denM, isIntV])
  | strAdd =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨o, s, rfl, hs⟩ := string_payload hm hr (hstring rfl)
    obtain ⟨p, t, rfl, ht⟩ := string_payload hm hv (hstring rfl)
    rw [invoke_string_add hm (string_class hm hr (hstring rfl)) hs ht hfree, string_add_run]
    simp only [Builtins.runStrings, Builtins.binArg, Builtins.strPayload?, hs, ht]
    cases he : Builtins.concatEnc m.heap (.ref o) s (.ref p) t with
    | ok binary => exact stepSpec_string hm hk _ binary
    | error msg => trivial
  | notBool =>
    cases ha
    obtain ⟨b, rfl⟩ := bool_value hr
    cases b <;>
      rw [primitive_invoke (bid := "Object#!") hm
        (by simp [primitiveMethods, classOf]) rfl (by rfl)
        (by intro o ho; cases ho) (by rfl) (by rfl) hfree, bool_not_run] <;>
      exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | intCmp =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := int_value hr
    obtain ⟨y, rfl⟩ := int_value hv
    rw [primitive_invoke (bid := "Integer#<=>") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_cmp_run]
    exact stepSpec_value hm hk (by cases compare x y <;> simp [Builtins.ordValue, denM, isIntV])
  | intNil =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    rw [primitive_invoke (bid := "Object#nil?") (k := Boot.integerId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      int_nil_run]
    exact stepSpec_value hm hk (by simp [denM, isBoolV])
  | symToS =>
    cases ha
    obtain ⟨x, rfl⟩ := sym_value hr
    rw [primitive_invoke (bid := "Symbol#to_s") (k := Boot.symbolId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho) (by rfl) (by rfl) hfree,
      sym_to_s_run]
    exact stepSpec_string hm hk _ false
  | symEq =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨x, rfl⟩ := sym_value hr
    rw [primitive_invoke (bid := "Symbol#==") (k := Boot.symbolId) hm
      (by simp [primitiveMethods]) rfl (by rfl) (by intro o ho; cases ho)
      (sym_eq_defer hm x v hfree) (by rfl) hfree]
    exact sym_eq_step hm hk x v
  | arrayLength _ =>
    cases ha
    exact array_length_step hm hk hr hfree
  | strStartWith =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨o, s, rfl, hs⟩ := string_payload hm hr (hstring rfl)
    obtain ⟨p, t, rfl, ht⟩ := string_payload hm hv (hstring rfl)
    rw [primitive_invoke (bid := "String#start_with?") (k := Boot.stringId) hm
      (by simp [primitiveMethods]) (string_class hm hr (hstring rfl)) (by rfl)
      (by intro k hk; cases hk; exact ⟨s, hs⟩)
      (by simp [Builtins.deferTwin?, Builtins.reprDefer?, Builtins.coerceDefer?,
        nativeReal, rationalPayload?, complexPayload?, Builtins.toAryDefer?,
        Builtins.strCmpDefer?, Builtins.strCmpTwin?, Builtins.keyHashDefer?, hs, ht]) (by rfl) hfree]
    have he : Builtins.runObjects "String#start_with?" (.ref o) [.ref p] m =
        .ok (.bool (s.startsWith t)) m := by
      change Builtins.runStrings "String#start_with?" (.ref o) [.ref p] m = _
      simp only [Builtins.runStrings, Builtins.anyStrArg, Builtins.strPayload?, hs, ht]
      by_cases hmatch : s.startsWith t <;> simp [hmatch]
    simp only [Builtins.run]
    repeat' split
    all_goals first | trivial | (rw [he]; exact stepSpec_value hm hk (by simp [denM, isBoolV])) | skip
  | strCaseEq =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨o, s, rfl, hs⟩ := string_payload hm hr (hstring rfl)
    obtain ⟨p, t, rfl, ht⟩ := string_payload hm hv (hstring rfl)
    rw [primitive_invoke (bid := "String#==") (k := Boot.stringId) hm
      (by simp [primitiveMethods]) (string_class hm hr (hstring rfl)) (by rfl)
      (by intro k hk; cases hk; exact ⟨s, hs⟩)
      (by simp [Builtins.deferTwin?, Builtins.reprDefer?, Builtins.coerceDefer?,
        nativeReal, rationalPayload?, complexPayload?, Builtins.toAryDefer?,
        Builtins.strCmpDefer?, Builtins.strCmpTwin?, Builtins.keyHashDefer?, hs]) (by rfl) hfree]
    have he : Builtins.runObjects "String#==" (.ref o) [.ref p] m =
        .ok (.bool (valueEql m.heap (.ref o) (.ref p))) m := by
      change Builtins.runStrings "String#==" (.ref o) [.ref p] m = _
      simp [Builtins.runStrings, Builtins.binArg, Builtins.strPayload?, hs, ht]
    simp only [Builtins.run]
    repeat' split
    all_goals first | trivial | (rw [he]; exact stepSpec_value hm hk (by simp [denM, isBoolV])) | skip
  | strSplit =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨o, s, rfl, hs⟩ := string_payload hm hr (hstring rfl)
    obtain ⟨p, t, rfl, ht⟩ := string_payload hm hv (hstring rfl)
    rw [primitive_invoke (bid := "String#split") (k := Boot.stringId) hm
      (by simp [primitiveMethods]) (string_class hm hr (hstring rfl)) (by rfl)
      (by intro k hk; cases hk; exact ⟨s, hs⟩)
      (by simp [Builtins.deferTwin?, Builtins.reprDefer?, Builtins.coerceDefer?,
        nativeReal, rationalPayload?, complexPayload?, Builtins.toAryDefer?,
        Builtins.strCmpDefer?, Builtins.strCmpTwin?, Builtins.keyHashDefer?, hs]) (by rfl) hfree]
    exact string_split_run hm hk hs ht
  | strMatchQ =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨o, s, rfl, hs⟩ := string_payload hm hr (hstring rfl)
    rw [primitive_invoke (bid := "String#match?") (k := Boot.stringId) hm
      (by simp [primitiveMethods]) (string_class hm hr (hstring rfl)) (by rfl)
      (by intro k hk; cases hk; exact ⟨s, hs⟩)
      (by simp [Builtins.deferTwin?, Builtins.reprDefer?, Builtins.coerceDefer?,
        nativeReal, rationalPayload?, complexPayload?, Builtins.toAryDefer?,
        Builtins.strCmpDefer?, Builtins.strCmpTwin?, Builtins.keyHashDefer?, hs]) (by rfl) hfree]
    exact string_match_run hm hk hs
  | arrayFirst _ =>
    cases ha
    exact array_first_step hm hk hr hfree
  | arrayLast _ =>
    cases ha
    exact array_last_step hm hk hr hfree
  | arrayEmpty _ =>
    cases ha
    exact array_empty_step hm hk hr hfree
  | strEmpty =>
    cases ha
    exact strEmpty_step hm hk hr hfree (hstring rfl)
  | strUpcase =>
    cases ha
    exact strUpcase_step hm hk hr hfree (hstring rfl)
  | strDowncase =>
    cases ha
    exact strDowncase_step hm hk hr hfree (hstring rfl)
  | strStrip =>
    cases ha
    exact strStrip_step hm hk hr hfree (hstring rfl)
  | strReverse =>
    cases ha
    exact strReverse_step hm hk hr hfree (hstring rfl)
  | strEndWith =>
    cases ha
    rename_i v vs hv hs
    cases hs
    exact strEndWith_step hm hk hr hv hfree (hstring rfl)
  | intAbs =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    exact intAbs_step x hm hk hfree
  | intEven =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    exact intEven_step x hm hk hfree
  | intOdd =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    exact intOdd_step x hm hk hfree
  | intSucc =>
    cases ha
    obtain ⟨x, rfl⟩ := int_value hr
    exact intSucc_step x hm hk hfree
  | arrayIndex _ =>
    cases ha
    rename_i v vs hv hs
    cases hs
    obtain ⟨i, rfl⟩ := int_value hv
    exact array_index_step hm hk hr i hfree
  | hashKey hpk _ =>
    cases ha
    rename_i key more hkey htail
    cases htail
    exact hash_key_step hm hk hr key hpk hkey hfree
  | hashIndex hpk _ =>
    cases ha
    rename_i key more hkey htail
    cases htail
    exact hash_index_step hm hk hr key hpk hkey hfree
  | arrayCompact _ =>
    cases ha
    exact array_compact_step hm hk hr hfree
  | arrayUniq _ =>
    cases ha
    exact array_uniq_step hm hk hr hfree
  | hashFetch hpk _ =>
    cases ha
    rename_i key more hkey htail
    cases htail
    exact hash_fetch_step hm hk hr key hpk hkey hfree
  | hashFetchDefault hpk _ _ =>
    cases ha
    rename_i key more hkey htail
    cases htail
    rename_i dflt rest hdflt hnil
    cases hnil
    exact hash_fetch_default_step hm hk hr key dflt hdflt hpk hkey hfree

#print axioms primitive_builtin
end Checker.Soundness.Typed
