import RubyCore.Machine

/-!
# Integer operators as values

What the Integer comparison builtins return, as `Bool` values of Lean
propositions. `Builtins` compares with `compare`; the lemmas here restate those
results with `decide`, so assertions can use `<` and `≤` directly.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

def ltV (x y : Int) : Value := .bool (decide (x < y))
def gtV (x y : Int) : Value := .bool (decide (y < x))
def leV (x y : Int) : Value := .bool (decide (x ≤ y))
def geV (x y : Int) : Value := .bool (decide (y ≤ x))
def eqV (x y : Int) : Value := .bool (decide (x = y))

theorem compare_lt (x y : Int) : (compare x y == .lt) = decide (x < y) := by
  by_cases h : x < y
  · simp [h, Int.compare_eq_lt.mpr h]
  · have : compare x y ≠ .lt := fun hc => h (Int.compare_eq_lt.mp hc)
    simp [h, this]

theorem compare_gt (x y : Int) : (compare x y == .gt) = decide (y < x) := by
  by_cases h : y < x
  · simp [h, Int.compare_eq_gt.mpr h]
  · have : compare x y ≠ .gt := fun hc => h (Int.compare_eq_gt.mp hc)
    simp [h, this]

theorem compare_ne_gt (x y : Int) : (compare x y != .gt) = decide (x ≤ y) := by
  rw [bne, compare_gt]; by_cases h : y < x <;> simp [h] <;> omega

theorem compare_ne_lt (x y : Int) : (compare x y != .lt) = decide (y ≤ x) := by
  rw [bne, compare_lt]; by_cases h : x < y <;> simp [h] <;> omega

theorem int_beq (x y : Int) : (x == y) = decide (x = y) := by
  by_cases h : x = y <;> simp [h]

theorem truthy_bool (b : Bool) : (Value.bool b).truthy = b := by cases b <;> rfl

end Books.ProgramLogic
