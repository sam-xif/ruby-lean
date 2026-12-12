import Books.Lib.Trace

/-!
# Looking at a run without `#eval`

A proof sent to the prover may not contain `#eval`: `#eval` of an `IO` action
runs it, so a proof text with one could run programs on the machine that checks
it. `#contract_trace k m` gives what `#eval Books.trace k m` gives, one line per
transition, as a message. It evaluates only `traceLines`, a pure function, on
the machine `m`, so a proof that uses it can still do nothing but compute.
-/
namespace Books.Contracts
open Lean Elab Command Meta RubyCore RubyCore.Interp

/-- One line per transition of up to `fuel` transitions from `m`, as
    `Books.trace` prints them. -/
def traceLines : Nat → Machine → Nat → List String
  | 0, _, _ => ["(out of fuel)"]
  | fuel + 1, m, i =>
    let line := s!"{i} stack={m.stack} frames={m.frames.size} heap={m.heap.objs.size} | " ++
      s!"{Trace.ctlBrief m.heap m.ctl} | {m.kont.map Trace.kontLabel}"
    match stepFn m with
    | .next m' => line :: traceLines fuel m' (i + 1)
    | .done v m' => [line, s!"DONE {Trace.valBrief m'.heap 3 v} out={m'.out.quote}"]
    | .uncaught _ _ => [line, "UNCAUGHT"]
    | .unsupported r => [line, s!"UNSUPPORTED {r}"]
    | .stuck r => [line, s!"STUCK {r}"]

/-- `traceLines` evaluated by the compiler: the term is built here, from a
    machine of type `Machine`, so nothing but `traceLines` runs. -/
private unsafe def evalTraceUnsafe (e : Lean.Expr) : TermElabM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e

@[implemented_by evalTraceUnsafe]
private opaque evalTrace (e : Lean.Expr) : TermElabM (List String)

/-- `#contract_trace k m`: the first `k` transitions from the machine `m`
    (concrete arguments only), one line each. -/
elab "#contract_trace " k:num m:term : command => liftTermElabM do
  let m ← Term.elabTerm m (some (mkConst ``Machine))
  Term.synthesizeSyntheticMVarsNoPostponing
  let m ← instantiateMVars m
  unless ← isDefEq (← inferType m) (mkConst ``Machine) do
    throwError "#contract_trace needs a Machine, not {← inferType m}"
  if m.hasFVar || m.hasMVar then
    throwError "#contract_trace needs a closed machine: give the arguments concrete values"
  let lines ← evalTrace (mkApp3 (mkConst ``traceLines) (mkNatLit k.getNat) m (mkNatLit 0))
  logInfo m!"{"\n".intercalate lines}"

end Books.Contracts
