import Books.ProgramLogic.Registry

/-!
# Worked example: `Arith.clamp`'s body

```ruby
def self.clamp(x, lo, hi)
  if x < lo
    lo
  elsif x > hi
    hi
  else
    x
  end
end
```

The body as the desugarer gives it (`Books/Contracts/Proved/DistanceBetween.lean`),
derived from the registry alone. From a frame where `x`, `lo` and `hi` are the
integers `x`, `lo` and `hi`, with `lo ≤ hi`, the body returns an integer `r` that
meets `clamp`'s postcondition. The world is any one in which `Integer#<` and
`Integer#>` are the builtins.
-/
set_option autoImplicit false
namespace Books.ProgramLogic.Examples.Clamp
open RubyCore Books.ProgramLogic

def body : Expr :=
  .if' (.send (some (.var .lvar "x")) "<" [.var .lvar "lo"] none)
    (.var .lvar "lo")
    (some (.if' (.send (some (.var .lvar "x")) ">" [.var .lvar "hi"] none)
      (.var .lvar "hi")
      (some (.var .lvar "x"))))

def lt (x y : Int) : Value := .bool (decide (x < y))
def gt (x y : Int) : Value := .bool (decide (x > y))

variable (x lo hi : Int)

def Pre : Assn := fun m =>
  m.getLocal "x" = .int x ∧ m.getLocal "lo" = .int lo ∧ m.getLocal "hi" = .int hi

/-- `clamp`'s postcondition, for the value the body returns. -/
def Post : Post := fun v _ =>
  ∃ r, v = .int r ∧ lo ≤ r ∧ r ≤ hi ∧ (r = x ∨ x < lo ∨ x > hi)

/-- The outer test's postcondition. -/
def Outer : Books.ProgramLogic.Post := fun v m => Pre x lo hi m ∧ v = lt x lo

/-- The inner test's postcondition. -/
def Inner : Books.ProgramLogic.Post := fun v m => Branch (Outer x lo hi) false m ∧ v = gt x hi

theorem truthy_bool (b : Bool) : (Value.bool b).truthy = b := by cases b <;> rfl

theorem outer_pre {m : Machine} {b : Bool} (h : Branch (Outer x lo hi) b m) :
    Pre x lo hi m ∧ decide (x < lo) = b := by
  obtain ⟨v, ⟨hp, rfl⟩, hb⟩ := h
  exact ⟨hp, by rw [lt, truthy_bool] at hb; exact hb⟩

theorem body_derivable (W : Assn) (hlt : IntBinop W "<" lt) (hgt : IntBinop W ">" gt)
    (hle : lo ≤ hi) :
    Derivable registry W (Pre x lo hi) body (Post x lo hi) := by
  intro J hJ
  refine (hJ.rule if_else) W _ (Outer x lo hi) _ _ _ _ ?_ ?_ ?_
  -- x < lo
  · refine (hJ.rule int_binop) W _ (fun v m => Pre x lo hi m ∧ v = .int x)
      (fun v w m => Pre x lo hi m ∧ v = .int x ∧ w = .int lo) _ "<" lt _ _ hlt trivial ?_ ?_ ?_
    · refine (hJ.rule local_read) W _ _ "x" ?_
      intro m h; exact ⟨h, h.1⟩
    · intro v
      refine (hJ.rule local_read) W _ _ "lo" ?_
      intro m h; exact ⟨h.1, h.2, h.1.2.1⟩
    · rintro v w m ⟨hp, rfl, rfl⟩; exact ⟨x, lo, rfl, rfl, hp, rfl⟩
  -- then: lo
  · refine (hJ.rule local_read) W _ _ "lo" ?_
    intro m h
    obtain ⟨⟨-, hlo, -⟩, hlt'⟩ := outer_pre x lo hi h
    refine ⟨lo, hlo, Int.le_refl _, hle, Or.inr (Or.inl ?_)⟩
    simpa using hlt'
  -- elsif x > hi
  refine (hJ.rule if_else) W _ (Inner x lo hi) _ _ _ _ ?_ ?_ ?_
  · refine (hJ.rule int_binop) W _ (fun v m => Branch (Outer x lo hi) false m ∧ v = .int x)
      (fun v w m => Branch (Outer x lo hi) false m ∧ v = .int x ∧ w = .int hi) _ ">" gt _ _ hgt
      trivial ?_ ?_ ?_
    · refine (hJ.rule local_read) W _ _ "x" ?_
      intro m h; exact ⟨h, (outer_pre x lo hi h).1.1⟩
    · intro v
      refine (hJ.rule local_read) W _ _ "hi" ?_
      intro m h; exact ⟨h.1, h.2, (outer_pre x lo hi h.1).1.2.2⟩
    · rintro v w m ⟨hp, rfl, rfl⟩; exact ⟨x, hi, rfl, rfl, hp, rfl⟩
  -- then: hi
  · refine (hJ.rule local_read) W _ _ "hi" ?_
    rintro m ⟨v, ⟨ho, rfl⟩, hb⟩
    obtain ⟨⟨-, -, hhi⟩, hge⟩ := outer_pre x lo hi ho
    rw [gt, truthy_bool] at hb
    refine ⟨hi, hhi, hle, Int.le_refl _, Or.inr (Or.inr ?_)⟩
    simpa using hb
  -- else: x
  · refine (hJ.rule local_read) W _ _ "x" ?_
    rintro m ⟨v, ⟨ho, rfl⟩, hb⟩
    obtain ⟨⟨hx, -, -⟩, hge⟩ := outer_pre x lo hi ho
    rw [gt, truthy_bool] at hb
    simp only [decide_eq_false_iff_not] at hge hb
    exact ⟨x, hx, by omega, by omega, Or.inl rfl⟩

/-- info: 'Books.ProgramLogic.Examples.Clamp.body_derivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_derivable

end Books.ProgramLogic.Examples.Clamp
