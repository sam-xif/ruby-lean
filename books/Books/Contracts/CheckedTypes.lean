import Books.TypeSoundness.Checker.Check.Rung

/-!
# What the type checker proved about a program

A contract whose arguments are objects of the program's classes is stated with the
type each object has: the class, and the instance variables `initialize` sets, with
their types (`Checker.Ty.inst`). The program says no such thing; the type checker
(`Books/TypeSoundness/Checker/`) works it out, from the `sig` on `initialize`, and
proves it.

`report` runs the checker, `validateD`, on a program and a proposed derivation, as
`validate-one` does, and for a program it accepts, prints the fields it proved for
each class's initializer: one line `FIELDS <class> <type>` each, the type as a Lean
term. The prover reads them (`prover/types.py`). They are not trusted: they say
what a statement is about, and the statement is printed in the header.
-/
set_option autoImplicit false
namespace Books.Contracts.CheckedTypes
open Checker

/-- The checker's verdict on the JSON `{"program": …, "deriv": …}`, and the fields
    of each class's initializer it checked. -/
def report (input : String) : String :=
  match Json.parse input with
  | .error e => s!"ERROR {e}"
  | .ok j =>
    let decoded : Except String (Expr × Deriv) := do
      let p ← Decode.program (← j.getObjVal? "program")
      let d ← Deriv.ofJson? (← j.getObjVal? "deriv")
      return (p, d)
    match decoded with
    | .error e => s!"ERROR {e}"
    | .ok (p, d) =>
      if !validateD p d then "REJECTED" else
      match Audit.check fuelD [] p d with
      | none => "REJECTED"
      | some c =>
        let own := c.cache.initializers.filter fun i => i.receiver == i.owner
        "ACCEPTED" ++ String.join (own.map fun i =>
          s!"\nFIELDS {i.receiver} {(repr i.body.fields).pretty 100000}")

end Books.Contracts.CheckedTypes
