import Books.ProgramLogic.Rules.Structural
import Books.ProgramLogic.Rules.Literal
import Books.ProgramLogic.Rules.Local
import Books.ProgramLogic.Rules.Ivar
import Books.ProgramLogic.Rules.Seq
import Books.ProgramLogic.Rules.If
import Books.ProgramLogic.Rules.IntOp
import Books.ProgramLogic.Rules.Const
import Books.ProgramLogic.Rules.Call

/-!
# The registry

Every rule of the logic, in one list. A derivation over `registry` uses these
rules and no others; `Closed.rule` takes one of them by name inside a derivation,
and proves its membership itself.

The audit at the end fails the build if any rule's soundness proof uses an axiom
beyond Lean's three, or if two rules share a name.
-/
set_option autoImplicit false
namespace Books.ProgramLogic

def registry : List Rule :=
  [ conseq, exists_pre, pure_pre, world_pre,
    int_lit, true_lit, false_lit, nil_lit, str_lit,
    local_read, local_write, ivar_read,
    seq_nil, seq_one, seq_cons,
    if_else, if_then,
    int_binop, const_top, method_call ]

/-- Use a registered rule inside a derivation over the registry. -/
theorem Closed.rule {J : Judge} (h : Closed registry J) (r : Rule)
    (hr : r ∈ registry := by simp [registry]) : r.form J :=
  h r hr

theorem registry_names_distinct : (registry.map (·.name)).Nodup := by decide

/-- info: 'Books.ProgramLogic.registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms registry

end Books.ProgramLogic
