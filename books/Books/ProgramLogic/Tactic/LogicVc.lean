import Books.ProgramLogic.Tactic.DeriveTriple
import Books.ProgramLogic.Worlds.ObjectArg

/-!
# `logic_vc`: the routine part of a verification condition

`derive_triple` leaves one goal, `∀ m, P m → wp m`, where `wp` nests what each
construct needs: a call's `CallThen` (a ghost meeting the specification's
precondition, and what follows for every answer), an operator's `OperandsThen`
(Integer operands), a constant's `TopLevel`. Most of it is bookkeeping, and
`logic_vc` does that part:

* it splits the precondition and substitutes its equations;
* it reads each parameter from the `LocalsAt` hypothesis about the current
  machine (`LocalsAt.getLocal_eq`);
* for a call, it takes the caller's locals as the ghost when the specification
  carries them (a field reader, `fields_reader_spec`), proves the precondition by
  `simp` (the receiver is one of the objects, by `slot_inj`), and after the call
  substitutes the answer the postcondition gives;
* it gives an operator's operands as the Integers they are.

What is left is the program's own logic: normally an equation or a comparison
between Integer expressions, which it tries to close by `simp` with commutativity
and associativity, and otherwise returns. A goal of another shape (a loop, a
branch on an unknown condition) is returned where the walk stopped, so a proof
continues from there.
-/
set_option autoImplicit false
namespace Books.ProgramLogic.LogicVc
open Lean Meta Elab Tactic

/-- Rewrite every parameter read `m.getLocal x` by the `LocalsAt` hypothesis about
    `m`, in the goal and in every hypothesis. -/
elab "rw_locals" : tactic => withMainContext do
  let mut hs : Array Expr := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if (← instantiateMVars d.type).isAppOf ``Books.ProgramLogic.LocalsAt then
        hs := hs.push d.toExpr
  for h in hs do
    let t ← Term.exprToSyntax h
    evalTactic (← `(tactic| try simp (disch := simp) only
      [LocalsAt.getLocal_eq $t, lookupL_cons, lookupL_nil, ite_true, ite_false] at *))

/-- One step of the walk: a call, the answer after it, an operator, or a constant. -/
syntax "vc_step" : tactic
macro_rules
  | `(tactic| vc_step) => `(tactic| first
    | (refine ⟨_, ⟨?_, by trivial, by assumption⟩, ?_⟩
       · rw_locals; simp)
    | (refine ⟨(), ⟨?_, ?_⟩, ?_⟩
       · first | rfl | assumption | trivial | (rw_locals; simp; done)
       · first | rfl | assumption | trivial | (rw_locals; simp; done))
    | (refine ⟨_, ⟨?_, ?_⟩, ?_⟩
       · first | rfl | assumption | trivial | (rw_locals; simp; done)
       · first | rfl | assumption | trivial | (rw_locals; simp; done))
    | (intro _ _ _ hp
       first
         | (obtain ⟨hw, _⟩ := hp
            rw_locals
            try simp at hw
            subst hw)
         | (rw_locals; try simp at hp; subst hp)
         | skip)
    | (refine ⟨_, _, rfl, rfl, ?_⟩)
    | (refine ⟨by assumption, ?_⟩))

/-- What is left once the walk stops: an Integer identity or comparison. -/
syntax "vc_finish" : tactic
macro_rules
  | `(tactic| vc_finish) => `(tactic| first
    | rfl
    | trivial
    | ac_rfl
    | (simp only [eqV, ltV, leV, gtV, geV, bool_truthy, decide_eq_true_eq, Value.int.injEq]; ac_rfl)
    | (simp [eqV, ltV, leV, gtV, geV, bool_truthy, Int.mul_comm, Int.mul_left_comm, Int.add_comm,
        Int.add_left_comm, Int.add_assoc, Int.mul_assoc, Int.add_mul, Int.mul_add]; done)
    | (intros; omega))

/-- `logic_vc`: see the module doc. -/
syntax "logic_vc" : tactic
macro_rules
  | `(tactic| logic_vc) => `(tactic| (
    intro m
    try simp only [and_imp]
    intros
    try subst_vars
    try simp only [List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left] at *
    try simp only [CallThen, OperandsThen]
    repeat vc_step
    try vc_finish))

end Books.ProgramLogic.LogicVc
