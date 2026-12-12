import Books.ProgramLogic.Tactic.Backward

/-!
# `derive_triple`: build a derivation by following the program

```lean
theorem body_derivable … : Derivable registry W Pre body Post := by
  derive_triple using hW
  -- what is left: the verification condition `∀ m, Pre m → …`
```

On a goal `Derivable R W P e Q`, or a judgment `J W P e Q` with `Closed R J` in
context, the tactic:

1. applies a `@[triple_rule]` lemma whose conclusion matches the expression `e`
   (`Tactic/Backward.lean`);
2. handles that lemma's premises **last to first**. A judgment premise is derived
   the same way. An entailment premise `∀ m, P m → …` whose `P` is still unknown is
   solved by taking `P` to be its right-hand side, so working backwards from `Q`
   fixes every assertion between statements;
3. looks up each fact the lemma takes (`@[triple_fact]`: `IntBinop W op f`, a
   method's `Spec`) among the hypotheses, and if one is missing tries the next
   lemma. So `x < y` and `Foo.bar(y)` are told apart by what the context knows;
4. tries each other side condition ("binding a local keeps `W`",
   `Closed R J`, `PlainArg b`) with `assumption`, `trivial`, and `solve_by_elim`
   over the terms given after `using`. While a goal still mentions an unknown it is
   tried with `assumption` alone, which fixes the unknown only from a hypothesis
   that matches the goal. Goals are retried until none closes.

What remains is returned as goals, beta-reduced: normally the single verification
condition `∀ m, P m → wp m`, where `P` is the precondition the derivation started
from, and any side condition the terms did not settle. An expression no lemma
matches is left as a judgment goal, to be derived by hand.

The tactic knows no rule by name. A new rule is used by it as soon as a lemma for
it carries `@[triple_rule]`.
-/
set_option autoImplicit false
namespace Books.ProgramLogic.DeriveTriple
open Lean Meta Elab Tactic

/-- `t` is a judgment about the judgment variable `J`: `J W P e Q` itself, or a
    judgment built from it such as `ArgsJ J W P es Q`, whose first argument is `J`. -/
def isJudgment (J : FVarId) (t : Expr) : Bool :=
  (t.getAppFn.isFVarOf J && t.getAppNumArgs == 4) ||
    (t.getAppFn.isConst && t.getAppNumArgs ≥ 1 && (t.getArg! 0).isFVarOf J)

/-- `t` is a fact labelled `@[triple_fact]`. -/
def isFact (facts : Array Name) (t : Expr) : Bool :=
  match t.getAppFn.constName? with
  | some c => facts.contains c
  | none => false

/-- Close `g`, whose last introduced hypothesis is `h`, by `h`, if the two unify
    without unfolding anything. This is how an unknown precondition is solved. -/
def closeByPremise (g : MVarId) (h : FVarId) : MetaM Bool := g.withContext do
  let s ← saveState
  if ← withReducible (isDefEq (← h.getType) (← g.getType)) then
    g.assign (.fvar h)
    return true
  s.restore
  return false

/-- Derive the judgment goal `g` backwards with `rules`, returning the goals left. -/
partial def derive (J : FVarId) (rules facts : Array Name) (g : MVarId) :
    MetaM (Array MVarId) := do
  if ← g.isAssigned then return #[]
  let s₀ ← saveState
  let (hs, g') ← g.intros
  let tgt ← instantiateMVars (← g'.getType)
  unless isJudgment J tgt do
    if let some h := hs.back? then
      if ← closeByPremise g' h then return #[]
    -- leave `g` itself, not introduced, for the side-condition stage
    s₀.restore
    return #[g]
  for r in rules do
    let s ← saveState
    try
      let gs ← g'.apply (← mkConstWithFreshMVarLevels r)
      -- a fact must be a hypothesis, or the rule does not apply
      for sub in gs do
        if isFact facts (← instantiateMVars (← sub.getType)) then sub.assumption
      let mut left := #[]
      for sub in gs.reverse do
        -- unknown assertions are assigned by the premises, not derived
        if ← isProp (← sub.getType) then left := left ++ (← derive J rules facts sub)
      return left
    catch _ => s.restore
  return #[g']

/-- `derive_triple`, or `derive_triple using t₁, t₂, …`: see the module doc. -/
syntax (name := deriveTriple) "derive_triple" (" using " term,+)? : tactic

@[tactic deriveTriple] def evalDeriveTriple : Tactic := fun stx => do
  let ts : Array Term := match stx[1].getOptional? with
    | some u => (u[1].getSepArgs.map (⟨·⟩))
    | none => #[]
  let g ← getMainGoal
  let g ← if (← whnfR (← g.getType)).isAppOf ``Books.ProgramLogic.Derivable then
      pure (← g.introN 2 [`J, `hJ]).2
    else pure g
  let some J := (← instantiateMVars (← g.getType)).getAppFn.fvarId?
    | throwError "derive_triple: the goal is not a judgment `J W P e Q` or `Derivable …`"
  let left ← derive J (← labelled `triple_rule) (← labelled `triple_fact) g
  let args : Array (TSyntax ``Lean.Parser.Tactic.SolveByElim.arg) := ts.map (⟨·.raw⟩)
  let disch ← `(tactic| first
    | assumption
    | trivial
    | (intros; solve_by_elim (maxDepth := 3) [$args,*]))
  -- Side conditions fix unknowns that other goals mention (an operator's value, for
  -- one), so a goal is tried only once it has none left, in passes until none closes.
  let byAssumption ← `(tactic| assumption)
  let mut pending := left
  let mut progress := true
  while progress do
    progress := false
    let mut next := #[]
    for h in pending do
      if ← h.isAssigned then
        progress := true
        continue
      let open? := (← instantiateMVars (← h.getType)).hasExprMVar
      let s ← saveState
      try
        let rest ← evalTacticAt (if open? then byAssumption else disch) h
        unless rest.isEmpty do throwError "unsolved"
        progress := true
      catch _ =>
        s.restore
        next := next.push h
    pending := next
  let mut remaining : List MVarId := []
  for h in pending do
    let t ← Core.betaReduce (← instantiateMVars (← h.getType))
    remaining := remaining ++ [← h.replaceTargetDefEq t]
  replaceMainGoal remaining

end Books.ProgramLogic.DeriveTriple
