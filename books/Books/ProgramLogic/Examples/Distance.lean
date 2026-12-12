import Books.ProgramLogic.Tactic.DeriveTriple
import Books.ProgramLogic.Worlds.Booted

/-!
# Worked example: the distance between two integers

```ruby
module Arith
  def self.distance(a, b)
    d = a - b
    if d < 0
      d = b - a
    end
    d
  end
end
```

The body below is what `desugar/bin/desugar` gives for this method. From a frame
where `a` and `b` are integers, it returns `r` with `0 ≤ r` and `r` either `a - b`
or `b - a`. The proof is a derivation from the registry, one rule per construct, which
`derive_triple` builds by following the body; the machine is never run. What is
left is one verification condition, that the precondition gives what the body
needs, and `simp` and `omega` prove it. The only facts about the world it needs are that
`Integer#-` and `Integer#<` are the builtins, and the booted world proves those
once (`Worlds/Booted.lean`).
-/
set_option autoImplicit false
namespace Books.ProgramLogic.Examples.Distance
open RubyCore Books.ProgramLogic

def body : Expr :=
  .seq [ .vasgn .lvar "d" (.send (some (.var .lvar "a")) "-" [.var .lvar "b"] none),
         .if' (.send (some (.var .lvar "d")) "<" [.int 0] none)
           (.vasgn .lvar "d" (.send (some (.var .lvar "b")) "-" [.var .lvar "a"] none))
           none,
         .var .lvar "d" ]

def subV (x y : Int) : Value := .int (x - y)

variable (a b : Int)

/-! ## The specification -/

/-- What `distance` promises of its result. -/
def Good (r : Int) : Prop := 0 ≤ r ∧ (r = a - b ∨ r = b - a)

/-- Before the body: `a` and `b` hold the arguments. -/
def Pre : Assn := fun m =>
  FrameReady m ∧ m.getLocal "a" = .int a ∧ m.getLocal "b" = .int b

/-- What the body returns. -/
def Post : Post := fun v _ => ∃ r, v = .int r ∧ Good a b r

/-! ## The derivation -/

theorem body_derivable (W : Assn) (hW : ∀ m x v, W m → W (m.setLocal x v))
    (hsub : IntBinop W "-" subV) (hlt : IntBinop W "<" ltV) :
    Derivable registry W (Pre a b) body (Post a b) := by
  derive_triple using hW
  -- what is left: `Pre a b` entails what the body needs, which `simp` reduces to
  -- its two cases, `a - b < 0` and `b ≤ a`
  rintro m ⟨hr, ha, hb⟩
  simp [triple_simp, subV, Post, Good, hr, ha, hb]
  omega

/-! ## The conclusion, in the booted world -/

/-- **`distance`'s body returns a good result**, from any frame where `a` and `b`
    hold integers, in the world of the booted core library. -/
theorem body_returns (m : Machine) (hc : Checker.Soundness.RootClean m)
    (hw : BootWorld (idle m)) (hp : Pre a b (idle m)) :
    ∃ r m', Returns (resume m body) (.int r) m' ∧ Good a b r := by
  obtain ⟨v, m', hret, -, r, rfl, hg⟩ :=
    (body_derivable a b BootWorld (fun _ _ _ h => h.setLocal _ _) boot_sub boot_lt).sound.returns
      hc hw hp
  exact ⟨r, m', hret, hg⟩

/-- info: 'Books.ProgramLogic.Examples.Distance.body_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_returns

end Books.ProgramLogic.Examples.Distance
