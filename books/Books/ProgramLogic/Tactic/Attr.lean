import Lean

/-!
# Attributes for `derive_triple`

They are declared in a file of their own because Lean only lets an attribute be
used in a module after the one that declares it.
-/

/-- A lemma `derive_triple` may apply backwards. Its conclusion is a judgment
    `J W P e Q`, and its premises are judgments, side conditions, or entailments
    `∀ m, P m → …`. See `Books/ProgramLogic/Tactic/Backward.lean`. -/
register_label_attr triple_rule

/-- Simp lemmas for the verification conditions `derive_triple` leaves:
    locals after a binding, truthiness, the operators' values. -/
register_simp_attr triple_simp
