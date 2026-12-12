import Lean

/-!
# Which parts of the logic a proof uses

`#logic_uses thm` lists the logic's theorems (`Books.ProgramLogic.*`) that the
proof of `thm` refers to. It follows the proof through every declaration of the
file it is run in, the proof's own lemmas, and stops at declarations of other
files: of those, it lists the logic's theorems and ignores the rest (definitions
such as `Triple`, which a statement mentions, and equation lemmas). So the list is
what the proof took from the logic directly, such as a rule's backward lemma
(`back_if_else`), `spec_of_body` or `holdsAt_of_triples`, and not what those use.

The contract prover runs it after an accepted proof and records the list, which
says which rules accepted proofs use.
-/
namespace Books.ProgramLogic
open Lean Elab Command

/-- An equation lemma Lean generated (`f.eq_1`, `f.eq_def`). -/
def isEquationLemma (n : Name) : Bool :=
  match n with
  | .str _ s => s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
  | _ => false

/-- The logic's theorems that `root`'s value refers to, through the declarations
of the current file. -/
def logicUses (env : Environment) (root : Name) : Array Name := Id.run do
  let logic := `Books.ProgramLogic
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := #[root]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if env.getModuleIdxFor? n |>.isSome then
      if logic.isPrefixOf n && !isEquationLemma n then
        if let some (.thmInfo _) := env.find? n then found := found.insert n
      continue
    let some ci := env.find? n | continue
    let refs := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => ci.type.getUsedConstants
    todo := todo ++ refs
  return found.toArray.qsort Name.lt

/-- `#logic_uses thm`: the logic's theorems `thm`'s proof uses, as one
message `program logic uses: [a, b, …]`. -/
elab "#logic_uses " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let uses := logicUses (← getEnv) n
  logInfo m!"program logic uses: [{", ".intercalate (uses.toList.map toString)}]"

end Books.ProgramLogic
