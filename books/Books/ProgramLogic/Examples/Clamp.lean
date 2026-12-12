import Books.ProgramLogic.Registry
import Books.ProgramLogic.Worlds.Booted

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
meets `clamp`'s postcondition. The derivation holds in any world in which
`Integer#<` and `Integer#>` are the builtins; `body_returns` instantiates it with
the booted world.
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

variable (x lo hi : Int)

def Pre : Assn := fun m =>
  m.getLocal "x" = .int x ∧ m.getLocal "lo" = .int lo ∧ m.getLocal "hi" = .int hi

/-- `clamp`'s postcondition, for the value the body returns. -/
def Post : Post := fun v _ =>
  ∃ r, v = .int r ∧ lo ≤ r ∧ r ≤ hi ∧ (r = x ∨ x < lo ∨ x > hi)

/-- The outer test's postcondition. -/
def Outer : Books.ProgramLogic.Post := fun v m => Pre x lo hi m ∧ v = ltV x lo

/-- The inner test's postcondition. -/
def Inner : Books.ProgramLogic.Post := fun v m => Branch (Outer x lo hi) false m ∧ v = gtV x hi

theorem outer_pre {m : Machine} {b : Bool} (h : Branch (Outer x lo hi) b m) :
    Pre x lo hi m ∧ decide (x < lo) = b := by
  obtain ⟨v, ⟨hp, rfl⟩, hb⟩ := h
  exact ⟨hp, by rw [ltV, truthy_bool] at hb; exact hb⟩

theorem body_derivable (W : Assn) (hlt : IntBinop W "<" ltV) (hgt : IntBinop W ">" gtV)
    (hle : lo ≤ hi) :
    Derivable registry W (Pre x lo hi) body (Post x lo hi) := by
  intro J hJ
  refine (hJ.rule if_else) W _ (Outer x lo hi) _ _ _ _ ?_ ?_ ?_
  -- x < lo
  · refine (hJ.rule int_binop) W _ (fun v m => Pre x lo hi m ∧ v = .int x)
      (fun v w m => Pre x lo hi m ∧ v = .int x ∧ w = .int lo) _ "<" ltV _ _ hlt trivial ?_ ?_ ?_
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
      (fun v w m => Branch (Outer x lo hi) false m ∧ v = .int x ∧ w = .int hi) _ ">" gtV _ _ hgt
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
    rw [gtV, truthy_bool] at hb
    refine ⟨hi, hhi, hle, Int.le_refl _, Or.inr (Or.inr ?_)⟩
    simpa using hb
  -- else: x
  · refine (hJ.rule local_read) W _ _ "x" ?_
    rintro m ⟨v, ⟨ho, rfl⟩, hb⟩
    obtain ⟨⟨hx, -, -⟩, hge⟩ := outer_pre x lo hi ho
    rw [gtV, truthy_bool] at hb
    simp only [decide_eq_false_iff_not] at hge hb
    exact ⟨x, hx, by omega, by omega, Or.inl rfl⟩

/-- **In the booted world**, the body returns a value meeting `clamp`'s
    postcondition. -/
theorem body_returns (m : Machine) (hc : Checker.Soundness.RootClean m)
    (hw : BootWorld (idle m)) (hp : Pre x lo hi (idle m)) (hle : lo ≤ hi) :
    ∃ v m', Returns (resume m body) v m' ∧ Post x lo hi v (idle m') := by
  obtain ⟨v, m', hr, -, hq⟩ :=
    (body_derivable x lo hi BootWorld boot_lt boot_gt hle).sound.returns hc hw hp
  exact ⟨v, m', hr, hq⟩

/-- info: 'Books.ProgramLogic.Examples.Clamp.body_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_returns

end Books.ProgramLogic.Examples.Clamp
