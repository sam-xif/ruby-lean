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
  machine (`LocalsAt.getLocal_eq`), through temporaries bound since (`&&`
  binds one), which keep `LocalsAt` (`LocalsAt.setLocal`);
* for a call, it takes the caller's locals as the ghost when the specification
  carries them (a field reader). With arguments at variable ids
  (`entries_reader_spec`) the ghost also holds the answer, chosen by the entry
  whose receiver unifies with the call's (`mem_pick`); at the first free ids
  (`fields_reader_spec`) `simp` proves the receiver is one of the objects, by
  `slot_inj`. After the call it substitutes the answer the postcondition gives;
* it gives an operator's operands as the Integers they are;
* at a branch (`Branches`) it continues in both cases, with the condition, as an
  Integer comparison, a hypothesis of each.

What is left is the program's own logic: normally an equation or a comparison
between Integer expressions, perhaps with `if`s from the method's answer, which
it tries to close by `ac_rfl`, `omega` after splitting the `if`s, or `simp` with
commutativity and associativity, and otherwise returns. A goal of another shape
(a loop) is returned where the walk stopped, so a proof continues from there.
-/
set_option autoImplicit false
namespace Books.ProgramLogic.LogicVc
open Lean Meta Elab Tactic

/-- Rewrite every parameter read `m.getLocal x` by the `LocalsAt` hypothesis about
    `m`, in the goal and in every hypothesis, through any temporaries bound since
    (`getLocal_setLocal_self`, `getLocal_setLocal_ne`). -/
elab "rw_locals" : tactic => withMainContext do
  let mut lemmas : Array Term := #[]
  let mut ready : Array Term := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if (← instantiateMVars d.type).isAppOf ``Books.ProgramLogic.LocalsAt then
        let t ← Term.exprToSyntax d.toExpr
        lemmas := lemmas.push (← `(LocalsAt.getLocal_eq $t))
        ready := ready.push (← `(LocalsAt.frameReady $t))
  let simpArgs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    (lemmas ++ #[← `(getLocal_setLocal_self), ← `(getLocal_setLocal_ne), ← `(lookupL_cons),
      ← `(lookupL_nil), ← `(ite_true), ← `(ite_false)]).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  let dischArgs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    (ready.push (← `(frameReady_setLocal))).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  evalTactic (← `(tactic| try simp (disch := simp [$dischArgs,*]) only [$simpArgs,*] at *))
  -- Decide which name each read is: the names are distinct literals.
  evalTactic (← `(tactic| try simp only [String.reduceEq, ↓reduceIte] at *))

/-- Fail on a goal whose statement is not known yet (a loop's invariant, left for
    the proof to give): a step would choose it, and the walk would not end. Fail
    too on a goal that is a value (an operand not yet determined): `assumption`
    would choose any value of its type. -/
elab "vc_known" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.getAppFn.isMVar then throwError "the goal is not known yet"
  unless ← Meta.isProp t do throwError "the goal is a value to choose, not a fact"

/-- Prove `LocalsAt L m'` from the hypothesis about the machine `m'` came from by
    binding temporaries (`LocalsAt.setLocal`), choosing `L` from it. -/
syntax "locals_at" : tactic
macro_rules
  | `(tactic| locals_at) => `(tactic| first
    | assumption
    | (apply LocalsAt.setLocal
       · locals_at
       · simp)
    | fail "no LocalsAt")

/-- Prove `(k, ?v) ∈ t` by the first entry whose key unifies with `k`, choosing `?v`:
    a field reader's table on arguments at variable ids (`entries_reader_spec`). -/
syntax "mem_pick" : tactic
macro_rules
  | `(tactic| mem_pick) => `(tactic| first
    | exact List.mem_cons_self ..
    | (apply List.mem_cons_of_mem; mem_pick))

/-- One step of the walk: a call, the answer after it, a branch, an operator, or a
    constant. -/
syntax "vc_step" : tactic
macro_rules
  | `(tactic| vc_step) => `(tactic| vc_known; first
    | (refine ⟨_, _, rfl, rfl, ?_⟩)
    | (rw_locals; refine ⟨_, _, rfl, rfl, ?_⟩)
    | (refine ⟨(?L, ?v), ⟨?mem, by trivial, ?loc⟩, ?_⟩
       case loc => locals_at
       case mem => rw_locals; mem_pick)
    | (refine ⟨_, ⟨?_, by trivial, by locals_at⟩, ?_⟩
       · rw_locals; try simp)
    | (refine ⟨(), ⟨?_, ?_⟩, ?_⟩
       · first | rfl | assumption | trivial | (rw_locals; try simp; try assumption; done)
       · first | rfl | assumption | trivial | (rw_locals; try simp; try assumption; done) | (rw_locals; try simp only [List.cons.injEq, and_true]; done))
    | ((try simp only [Branches])
       refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> (
         rw_locals
         try simp only [eqV, ltV, leV, gtV, geV, bool_truthy, decide_eq_true_eq,
           decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false] at hc))
    | (intro _ _ _ hp
       first
         | (obtain ⟨hw, _⟩ := hp
            rw_locals
            try simp at hw
            subst hw)
         | (rw_locals; try simp at hp; subst hp)
         | skip)
    | (refine ⟨by assumption, ?_⟩)
    -- Last, so that `first` runs every step above without error recovery: a step
    -- that does not apply fails rather than leaving `sorry`.
    | fail "no step applies")

/-- What is left once the walk stops: an Integer identity or comparison, perhaps
    with `if`s from a branch, under the branch conditions as hypotheses. -/
syntax "vc_finish" : tactic
macro_rules
  | `(tactic| vc_finish) => `(tactic| first
    | rfl
    | trivial
    | ac_rfl
    | (refine ⟨rfl, ?_⟩; assumption)
    | (rw_locals
       simp only [eqV, ltV, leV, gtV, geV, bool_truthy, decide_eq_true_eq, decide_eq_false_iff_not,
         RubyCore.Value.int.injEq] at *
       first
         | ac_rfl
         | omega
         | (split <;> first | rfl | omega | (exfalso; omega) | (simp only [RubyCore.Value.int.injEq]; omega))
         | (split <;> split <;> first | rfl | omega | (exfalso; omega) | (simp only [RubyCore.Value.int.injEq]; omega)))
    | (simp [eqV, ltV, leV, gtV, geV, bool_truthy, Int.mul_comm, Int.mul_left_comm, Int.add_comm,
        Int.add_left_comm, Int.add_assoc, Int.mul_assoc, Int.add_mul, Int.mul_add]; done)
    | fail "not closed")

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
    repeat' vc_step
    all_goals try vc_finish))

end Books.ProgramLogic.LogicVc
