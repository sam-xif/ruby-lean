import Books.ProgramLogic.Registry
import Books.ProgramLogic.Locals

/-!
# Worked example: an `if` over locals

```ruby
r = 0
if flag
  r = a
else
  r = 7
end
r
```

From a frame where `flag` is `f` and `a` is the integer `a`, the body returns `a`
if `f` is truthy and `7` if not. The derivation uses only the registry's rules,
and holds for every world invariant that binding a local keeps. The machine is
never run: every step is a rule.
-/
set_option autoImplicit false
namespace Books.ProgramLogic.Examples.IfLocals
open RubyCore Books.ProgramLogic

def body : Expr :=
  .seq [ .vasgn .lvar "r" (.int 0),
         .if' (.var .lvar "flag") (.vasgn .lvar "r" (.var .lvar "a"))
           (some (.vasgn .lvar "r" (.int 7))),
         .var .lvar "r" ]

variable (f : Value) (a : Int)

/-- What the body returns. -/
def result : Value := if f.truthy then .int a else .int 7

/-- Before the body, and after `r = 0`. -/
def Before : Assn := fun m =>
  FrameReady m ∧ m.getLocal "flag" = f ∧ m.getLocal "a" = .int a

/-- After the `if`. -/
def AfterIf : Assn := fun m => FrameReady m ∧ m.getLocal "r" = result f a

/-- The condition's postcondition: it read `flag`. -/
def Cond : Post := fun v m => Before f a m ∧ v = f

theorem body_derivable (W : Assn) (hW : ∀ m x v, W m → W (m.setLocal x v)) :
    Derivable registry W (Before f a) body (fun v _ => v = result f a) := by
  intro J hJ
  refine (hJ.rule seq_cons) W _ (Before f a) _ _ _ _ ?_ ?_
  -- r = 0
  · refine (hJ.rule local_write) W _ _ "r" _ (fun m v => hW m "r" v) ?_
    refine (hJ.rule int_lit) W _ _ 0 ?_
    rintro m ⟨hr, hf, ha⟩
    exact ⟨hr.setLocal _ _, by rw [getLocal_setLocal_ne _ _ (by decide), hf],
      by rw [getLocal_setLocal_ne _ _ (by decide), ha]⟩
  refine (hJ.rule seq_cons) W _ (AfterIf f a) _ _ _ _ ?_ ?_
  -- if flag then r = a else r = 7 end
  · refine (hJ.rule if_else) W _ (Cond f a) _ _ _ _ ?_ ?_ ?_
    · refine (hJ.rule local_read) W _ _ "flag" ?_
      intro m h; exact ⟨h, h.2.1⟩
    · refine (hJ.rule local_write) W _ _ "r" _ (fun m v => hW m "r" v) ?_
      refine (hJ.rule local_read) W _ _ "a" ?_
      rintro m ⟨v, ⟨⟨hr, -, ha⟩, rfl⟩, ht⟩
      refine ⟨hr.setLocal _ _, ?_⟩
      rw [getLocal_setLocal_self hr, ha, result, if_pos ht]
    · refine (hJ.rule local_write) W _ _ "r" _ (fun m v => hW m "r" v) ?_
      refine (hJ.rule int_lit) W _ _ 7 ?_
      rintro m ⟨v, ⟨⟨hr, -, -⟩, rfl⟩, ht⟩
      refine ⟨hr.setLocal _ _, ?_⟩
      rw [getLocal_setLocal_self hr, result, if_neg (by simp [ht])]
  -- r
  · refine (hJ.rule seq_one) W _ _ _ ?_
    refine (hJ.rule local_read) W _ _ "r" ?_
    intro m h; exact h.2

/-- **The body returns `result f a`**, from any machine in such a frame. -/
theorem body_returns (W : Assn) (hW : ∀ m x v, W m → W (m.setLocal x v)) (m : Machine)
    (hc : Checker.Soundness.RootClean m) (hw : W (idle m)) (hp : Before f a (idle m)) :
    ∃ m', Returns (resume m body) (result f a) m' := by
  obtain ⟨v, m', hr, -, rfl⟩ := (body_derivable f a W hW).sound.returns hc hw hp
  exact ⟨m', hr⟩

/-- info: 'Books.ProgramLogic.Examples.IfLocals.body_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_returns

end Books.ProgramLogic.Examples.IfLocals
