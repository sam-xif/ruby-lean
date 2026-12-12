import Books.ProgramLogic.Worlds.HeapWorld
import Books.Lib.Boot
import Books.Lib.Exec
import Books.ProgramLogic.IntOps

/-!
# The booted world

`BootWorld` is the world of the booted core library with its prelude
(`Books.start`), and any objects allocated after it. Its Integer operators are the
builtins: each `IntBinop` fact below is one kernel evaluation of `invoke` with the
machine, the call site, both integers and the extra objects unknown.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

/-- The booted heap, before any program runs. -/
def bootHeap : Heap := (Books.start .nil).heap

abbrev BootWorld : Assn := HeapWorld bootHeap

/-- Each fact is `invoke` evaluated by the kernel, one call site at a time. -/
local macro "boot_invoke" : tactic =>
  `(tactic| (apply IntBinop.of_grownHeap; intro m site x y extra; cases site <;> kernel_rfl))

theorem boot_add : IntBinop BootWorld "+" (fun x y => .int (x + y)) := by boot_invoke
theorem boot_sub : IntBinop BootWorld "-" (fun x y => .int (x - y)) := by boot_invoke
theorem boot_mul : IntBinop BootWorld "*" (fun x y => .int (x * y)) := by boot_invoke

theorem boot_lt' : IntBinop BootWorld "<" (fun x y => .bool (compare x y == .lt)) := by
  boot_invoke
theorem boot_gt' : IntBinop BootWorld ">" (fun x y => .bool (compare x y == .gt)) := by
  boot_invoke
theorem boot_le' : IntBinop BootWorld "<=" (fun x y => .bool (compare x y != .gt)) := by
  boot_invoke
theorem boot_ge' : IntBinop BootWorld ">=" (fun x y => .bool (compare x y != .lt)) := by
  boot_invoke
theorem boot_eq' : IntBinop BootWorld "==" (fun x y => .bool (x == y)) := by boot_invoke

theorem boot_lt : IntBinop BootWorld "<" ltV :=
  boot_lt'.congr fun x y => by rw [ltV, compare_lt]
theorem boot_gt : IntBinop BootWorld ">" gtV :=
  boot_gt'.congr fun x y => by rw [gtV, compare_gt]
theorem boot_le : IntBinop BootWorld "<=" leV :=
  boot_le'.congr fun x y => by rw [leV, compare_ne_gt]
theorem boot_ge : IntBinop BootWorld ">=" geV :=
  boot_ge'.congr fun x y => by rw [geV, compare_ne_lt]
theorem boot_eq : IntBinop BootWorld "==" eqV :=
  boot_eq'.congr fun x y => by rw [eqV, int_beq]

/-- info: 'Books.ProgramLogic.boot_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boot_lt

end Books.ProgramLogic
