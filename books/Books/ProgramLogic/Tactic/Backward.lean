import Books.ProgramLogic.Registry
import Books.ProgramLogic.Locals
import Books.ProgramLogic.IntOps
import Books.ProgramLogic.Tactic.Attr

/-!
# The registry's rules, in backward form

`derive_triple` works from the postcondition back. It applies a lemma whose
conclusion matches the goal's expression, then handles the lemma's premises last
to first. For that to fix every in-between assertion, a lemma's premises have to
be in *backward form*:

* a judgment premise's postcondition is known once the premises after it are
  done, and its precondition is either the goal's own or a fresh unknown that the
  premise's derivation determines;
* a leaf's premise is an entailment `∀ m, P m → …`. When `P` is unknown, it is
  solved by taking `P` to be the right-hand side (the weakest precondition); when
  `P` is known, the entailment is a verification condition left to the user.

Most rules are in backward form already, and their lemma here is the rule itself.
`if_else`, `if_then` and `int_binop` name an in-between assertion that is not
fixed by later premises, so their lemmas choose it: the condition's postcondition
says what each branch needs, and the receiver's says what the argument needs.

A new rule joins `derive_triple` by a lemma here tagged `@[triple_rule]`. Every
lemma takes `Closed registry J`, so a derivation built by the tactic uses
registered rules only.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

/-- What a branch needs, as the condition's postcondition. -/
def Branches (Pt Pf : Assn) : Post := fun v m => (v.truthy = true → Pt m) ∧ (v.truthy = false → Pf m)

theorem branches_true {Pt Pf : Assn} (m : Machine) (h : Branch (Branches Pt Pf) true m) : Pt m :=
  let ⟨_, hb, ht⟩ := h; hb.1 ht

theorem branches_false {Pt Pf : Assn} (m : Machine) (h : Branch (Branches Pt Pf) false m) :
    Pf m :=
  let ⟨_, hb, ht⟩ := h; hb.2 ht

section
variable {J : Judge} (hJ : Closed registry J) {W : Assn}
include hJ

/-! ## Rules that are already in backward form -/

@[triple_rule] theorem back_int_lit {P : Assn} {Q : Post} {n : Int}
    (h : ∀ m, P m → Q (.int n) m) : J W P (.int n) Q := (hJ.rule int_lit) W P Q n h
@[triple_rule] theorem back_true_lit {P : Assn} {Q : Post}
    (h : ∀ m, P m → Q (.bool true) m) : J W P .tru Q := (hJ.rule true_lit) W P Q h
@[triple_rule] theorem back_false_lit {P : Assn} {Q : Post}
    (h : ∀ m, P m → Q (.bool false) m) : J W P .fls Q := (hJ.rule false_lit) W P Q h
@[triple_rule] theorem back_nil_lit {P : Assn} {Q : Post}
    (h : ∀ m, P m → Q .nil m) : J W P .nil Q := (hJ.rule nil_lit) W P Q h
@[triple_rule] theorem back_str_lit {P : Assn} {Q : Post} {s : String}
    (hw : ∀ m, W m → W (Builtins.allocStr m s).2)
    (h : ∀ m, P m → Q (Builtins.allocStr m s).1 (Builtins.allocStr m s).2) :
    J W P (.str s) Q := (hJ.rule str_lit) W P Q s hw h

@[triple_rule] theorem back_local_read {P : Assn} {Q : Post} {x : String}
    (h : ∀ m, P m → Q (m.getLocal x) m) : J W P (.var .lvar x) Q :=
  (hJ.rule local_read) W P Q x h
@[triple_rule] theorem back_local_write {P : Assn} {Q : Post} {x : String} {e : Expr}
    (hw : ∀ m v, W m → W (m.setLocal x v))
    (h : J W P e (fun v m => Q v (m.setLocal x v))) : J W P (.vasgn .lvar x e) Q :=
  (hJ.rule local_write) W P Q x e hw h

@[triple_rule] theorem back_seq_nil {P : Assn} {Q : Post}
    (h : ∀ m, P m → Q .nil m) : J W P (.seq []) Q := (hJ.rule seq_nil) W P Q h
@[triple_rule] theorem back_seq_one {P : Assn} {Q : Post} {e : Expr}
    (h : J W P e Q) : J W P (.seq [e]) Q := (hJ.rule seq_one) W P Q e h
@[triple_rule] theorem back_seq_cons {P Q : Assn} {R : Post} {e e' : Expr} {rest : List Expr}
    (h₁ : J W P e (fun _ => Q)) (h₂ : J W Q (.seq (e' :: rest)) R) :
    J W P (.seq (e :: e' :: rest)) R :=
  (hJ.rule seq_cons) W P Q R e e' rest h₁ h₂

/-! ## Rules whose in-between assertion the lemma chooses -/

@[triple_rule] theorem back_if_else {P Pt Pf : Assn} {Q : Post} {c t e : Expr}
    (hc : J W P c (Branches Pt Pf)) (ht : J W Pt t Q) (he : J W Pf e Q) :
    J W P (.if' c t (some e)) Q :=
  (hJ.rule if_else) W P (Branches Pt Pf) Q c t e hc
    ((hJ.rule conseq) W _ _ _ _ t branches_true ht (fun _ _ h => h))
    ((hJ.rule conseq) W _ _ _ _ e branches_false he (fun _ _ h => h))

@[triple_rule] theorem back_if_then {P Pt : Assn} {Q : Post} {c t : Expr}
    (hc : J W P c (Branches Pt (Q .nil))) (ht : J W Pt t Q) :
    J W P (.if' c t none) Q :=
  (hJ.rule if_then) W P (Branches Pt (Q .nil)) Q c t hc
    ((hJ.rule conseq) W _ _ _ _ t branches_true ht (fun _ _ h => h)) branches_false

/-- What the argument of an Integer operator needs: both operands are Integers,
    and `Q` holds of the operator's value. -/
def OperandsThen (f : Int → Int → Value) (Q : Post) (v : Value) : Post := fun w m =>
  ∃ x y, v = .int x ∧ w = .int y ∧ Q (f x y) m

@[triple_rule] theorem back_int_binop {P : Assn} {A : Post} {Q : Post} {op : String}
    {f : Int → Int → Value} {a b : Expr}
    (hop : IntBinop W op f) (hb : PlainArg b)
    (ha : J W P a A) (hb' : ∀ v, J W (A v) b (OperandsThen f Q v)) :
    J W P (.send (some a) op [b] none) Q :=
  (hJ.rule int_binop) W P A (OperandsThen f Q) Q op f a b hop hb ha hb' (fun _ _ _ h => h)

end

/-! ## Simp lemmas for the verification conditions -/

attribute [triple_simp] getLocal_setLocal_ne getLocal_setLocal_self frameReady_setLocal
  truthy_bool Branches OperandsThen ltV gtV leV geV eqV Value.int.injEq Value.bool.injEq

end Books.ProgramLogic
