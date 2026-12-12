import Books.ProgramLogic.Triple

/-!
# Rules, and derivations from a set of them

A rule is written once, against the judgment as a parameter (`form : Judge → Prop`),
and carries its soundness as a field (`sem : form Triple`). A rule cannot be built
without its proof.

`Derivable R W P e Q` says the triple follows from the rules in `R` and nothing
else: it holds of every judgment closed under them. The real `Triple` is one, so
a derivation is sound (`Derivable.sound`). This is the device of the
type-soundness book's `Clink` (`Books/TypeSoundness/Registry/Spec.lean`), with a
triple as the semantic reading.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

/-- A judgment: anything with the shape of a triple. -/
abbrev Judge := Assn → Assn → Expr → Post → Prop

/-- A rule of the logic, with its soundness proof. -/
structure Rule where
  name : String
  /-- The rule, stated for any judgment `J`. -/
  form : Judge → Prop
  /-- The rule holds of the real triple. -/
  sem : form Triple

/-- `J` satisfies every rule in `R`. -/
def Closed (R : List Rule) (J : Judge) : Prop := ∀ r ∈ R, r.form J

/-- The triple is derivable from the rules in `R` alone. -/
def Derivable (R : List Rule) (W P : Assn) (e : Expr) (Q : Post) : Prop :=
  ∀ J, Closed R J → J W P e Q

theorem Closed.triple (R : List Rule) : Closed R Triple := fun r _ => r.sem

theorem Derivable.sound {R : List Rule} {W P : Assn} {e : Expr} {Q : Post}
    (h : Derivable R W P e Q) : Triple W P e Q :=
  h Triple (Closed.triple R)

/-- Use a rule of `R` inside a derivation. -/
theorem Closed.use {R : List Rule} {J : Judge} (h : Closed R J) {r : Rule} (hr : r ∈ R) :
    r.form J :=
  h r hr

end Books.ProgramLogic
