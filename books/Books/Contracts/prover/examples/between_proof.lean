/-! The call runs to the test `a > b`, and each branch runs on through the
postcondition's `&&` and `||`, each of which is another test. -/

abbrev P (a b : Int) : Machine := start (post a b)

theorem s0 (a b : Int) :
    stepN 43 (P a b) = some ((after 43 (P a b)).test (compare a b == .gt)) := by kernel_rfl

/-! `a > b`: the result is `a - b`. -/
abbrev T1 (a b : Int) : Machine := (after 43 (P a b)).test true
theorem t1 (a b : Int) :
    stepN 44 (T1 a b) = some ((after 44 (T1 a b)).test (compare (a - b) 0 != .lt)) := by kernel_rfl
abbrev T2 (a b : Int) : Machine := (after 44 (T1 a b)).test true
theorem t2 (a b : Int) :
    stepN 16 (T2 a b) = some ((after 16 (T2 a b)).test (a - b == a - b)) := by kernel_rfl
abbrev T3 (a b : Int) : Machine := (after 16 (T2 a b)).test true
theorem t3 (a b : Int) : stepN 6 (T3 a b) = some (after 6 (T3 a b)) := by kernel_rfl
theorem t3_done (a b : Int) :
    stepFn (after 6 (T3 a b)) = .done (outcome (after 6 (T3 a b))).1 (outcome (after 6 (T3 a b))).2 := by
  kernel_rfl
theorem t3_value (a b : Int) : (outcome (after 6 (T3 a b))).1 = .bool (a - b == a - b) := by kernel_rfl


/-! `a ≤ b`: the result is `b - a`. -/
abbrev F1 (a b : Int) : Machine := (after 43 (P a b)).test false
theorem f1 (a b : Int) :
    stepN 44 (F1 a b) = some ((after 44 (F1 a b)).test (compare (b - a) 0 != .lt)) := by kernel_rfl
abbrev F2 (a b : Int) : Machine := (after 44 (F1 a b)).test true
theorem f2 (a b : Int) :
    stepN 16 (F2 a b) = some ((after 16 (F2 a b)).test (b - a == a - b)) := by kernel_rfl
abbrev F3 (a b : Int) (t : Bool) : Machine := (after 16 (F2 a b)).test t
theorem f3 (a b : Int) : stepN 14 (F3 a b false) = some (after 14 (F3 a b false)) := by kernel_rfl
theorem f3_done (a b : Int) :
    stepFn (after 14 (F3 a b false)) =
      .done (outcome (after 14 (F3 a b false))).1 (outcome (after 14 (F3 a b false))).2 := by
  kernel_rfl
theorem f3_value (a b : Int) : (outcome (after 14 (F3 a b false))).1 = .bool (b - a == b - a) := by
  kernel_rfl
theorem f4 (a b : Int) : stepN 6 (F3 a b true) = some (after 6 (F3 a b true)) := by kernel_rfl
theorem f4_done (a b : Int) :
    stepFn (after 6 (F3 a b true)) =
      .done (outcome (after 6 (F3 a b true))).1 (outcome (after 6 (F3 a b true))).2 := by
  kernel_rfl
theorem f4_value (a b : Int) : (outcome (after 6 (F3 a b true))).1 = .bool (b - a == a - b) := by
  kernel_rfl

/-! The two branches, with the tests' values decided by the arithmetic. -/

theorem proof : Statement := by
  intro a b _
  by_cases h : b < a
  · have e0 : (compare a b == .gt) = true := by rw [cmp_gt]; simp [h]
    have e1 : (compare (a - b) 0 != .lt) = true := by rw [cmp_ne_lt]; simp; omega
    have e2 : (a - b == a - b) = true := by simp
    have r := stepN_add (stepN_add (stepN_add (stepN_test (s0 a b) e0)
      (stepN_test (t1 a b) e1)) (stepN_test (t2 a b) e2)) (t3 a b)
    exact Accepts.of_outcome r (t3_done a b) (by rw [t3_value]; simp)
  · have e0 : (compare a b == .gt) = false := by rw [cmp_gt]; simp [h]
    have e1 : (compare (b - a) 0 != .lt) = true := by rw [cmp_ne_lt]; simp; omega
    have r := stepN_add (stepN_add (stepN_test (s0 a b) e0) (stepN_test (f1 a b) e1)) (f2 a b)
    by_cases hab : a = b
    · subst hab
      have e2 : (a - a == a - a) = true := by simp
      exact Accepts.of_outcome (stepN_add (stepN_test r e2) (f4 a a)) (f4_done a a)
        (by rw [f4_value]; simp)
    · have e2 : (b - a == a - b) = false := by rw [beq_int]; simp; omega
      exact Accepts.of_outcome (stepN_add (stepN_test r e2) (f3 a b)) (f3_done a b)
        (by rw [f3_value]; simp)
