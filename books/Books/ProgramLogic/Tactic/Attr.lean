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

/-- A fact a rule takes from the context, such as `IntBinop W op f` or a method's
    `Spec`. When `derive_triple` applies a rule, a premise that is such a fact must
    be a hypothesis, or the rule does not apply: this is how it tells an operator
    from a method call. -/
register_label_attr triple_fact

/-- Simp lemmas for the verification conditions `derive_triple` leaves:
    locals after a binding, truthiness, the operators' values. -/
register_simp_attr triple_simp
