import Books.ProgramLogic.Tactic.DeriveTriple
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
derived from the registry by `derive_triple`. From a frame where `x`, `lo` and `hi` are the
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

theorem body_derivable (W : Assn) (hlt : IntBinop W "<" ltV) (hgt : IntBinop W ">" gtV)
    (hle : lo ≤ hi) :
    Derivable registry W (Pre x lo hi) body (Post x lo hi) := by
  derive_triple
  rintro m ⟨hx, hlo, hhi⟩
  simp [triple_simp, Post, hx, hlo, hhi]
  omega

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
