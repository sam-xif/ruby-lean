import Books.ProgramLogic.Registry
import Books.ProgramLogic.Tactic.DeriveTriple
import Books.ProgramLogic.Contract
import Books.ProgramLogic.Builtin
import Books.ProgramLogic.IntOps
import Books.ProgramLogic.Worlds.HeapWorld
import Books.ProgramLogic.Worlds.ArrayArg
import Books.ProgramLogic.Worlds.ObjectArg
import Books.ProgramLogic.Worlds.Placed
import Books.ProgramLogic.Tactic.LogicVc
import Books.ProgramLogic.Usage

/-!
# What a contract proof imports

The contract prover's typed headers (`Books/Contracts/prover/lean.py`) import this
module, so that a proof can be written in the logic: the registry and
`derive_triple`, the bridge to `HoldsAt` (`holdsAt_of_triples`), specifications for
the program's methods (`spec_of_body`) and for builtins (`spec_of_step`, and the
array argument's in `Worlds/ArrayArg.lean`), and `#logic_uses`, which the prover
runs to record what an accepted proof used.

A new rule is in the registry, and so here, once `Registry.lean` lists it; a new
world or builtin specification file is added to the imports above.
-/
