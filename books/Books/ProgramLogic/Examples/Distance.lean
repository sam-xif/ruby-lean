import Books.ProgramLogic.Registry
import Books.ProgramLogic.Locals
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
or `b - a`. The proof is a derivation from the registry, one rule per construct;
the machine is never run. The only facts about the world it needs are that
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

/-! ## The specification, and the assertions between statements -/

/-- What `distance` promises of its result. -/
def Good (r : Int) : Prop := 0 ≤ r ∧ (r = a - b ∨ r = b - a)

/-- Before the body: `a` and `b` hold the arguments. -/
def Pre : Assn := fun m =>
  FrameReady m ∧ m.getLocal "a" = .int a ∧ m.getLocal "b" = .int b

/-- After `d = a - b`. -/
def AfterSub : Assn := fun m => Pre a b m ∧ m.getLocal "d" = .int (a - b)

/-- The test `d < 0`: its value, from the state after `d = a - b`. -/
def Test : Post := fun v m => AfterSub a b m ∧ v = ltV (a - b) 0

/-- After the `if`: `d` holds a good result. -/
def AfterIf : Assn := fun m => FrameReady m ∧ ∃ r, m.getLocal "d" = .int r ∧ Good a b r

/-- What the body returns. -/
def Post : Post := fun v _ => ∃ r, v = .int r ∧ Good a b r

/-- Inside a branch of the `if`, the test came out as `t`. -/
theorem test_pre {m : Machine} {t : Bool} (h : Branch (Test a b) t m) :
    AfterSub a b m ∧ decide (a - b < 0) = t := by
  obtain ⟨v, ⟨hp, rfl⟩, ht⟩ := h
  exact ⟨hp, by rw [ltV, truthy_bool] at ht; exact ht⟩

/-! ## The derivation -/

theorem body_derivable (W : Assn) (hW : ∀ m x v, W m → W (m.setLocal x v))
    (hsub : IntBinop W "-" subV) (hlt : IntBinop W "<" ltV) :
    Derivable registry W (Pre a b) body (Post a b) := by
  intro J hJ
  -- d = a - b
  refine (hJ.rule seq_cons) W _ (AfterSub a b) _ _ _ _ ?_ ?_
  · refine (hJ.rule local_write) W _ _ "d" _ (fun m v => hW m "d" v) ?_
    refine (hJ.rule int_binop) W _ (fun v m => Pre a b m ∧ v = .int a)
      (fun v w m => Pre a b m ∧ v = .int a ∧ w = .int b) _ "-" subV _ _ hsub trivial ?_ ?_ ?_
    · refine (hJ.rule local_read) W _ _ "a" ?_
      intro m h; exact ⟨h, h.2.1⟩
    · intro v
      refine (hJ.rule local_read) W _ _ "b" ?_
      intro m h; exact ⟨h.1, h.2, h.1.2.2⟩
    · rintro v w m ⟨⟨hr, ha, hb⟩, rfl, rfl⟩
      refine ⟨a, b, rfl, rfl, ⟨hr.setLocal _ _, ?_, ?_⟩, getLocal_setLocal_self hr _ _⟩
      · rw [getLocal_setLocal_ne _ _ (by decide), ha]
      · rw [getLocal_setLocal_ne _ _ (by decide), hb]
  -- if d < 0 then d = b - a end
  refine (hJ.rule seq_cons) W _ (AfterIf a b) _ _ _ _ ?_ ?_
  · refine (hJ.rule if_then) W _ (Test a b) _ _ _ ?_ ?_ ?_
    -- the test d < 0
    · refine (hJ.rule int_binop) W _ (fun v m => AfterSub a b m ∧ v = .int (a - b))
        (fun v w m => AfterSub a b m ∧ v = .int (a - b) ∧ w = .int 0) _ "<" ltV _ _ hlt
        trivial ?_ ?_ ?_
      · refine (hJ.rule local_read) W _ _ "d" ?_
        intro m h; exact ⟨h, h.2⟩
      · intro v
        refine (hJ.rule int_lit) W _ _ 0 ?_
        intro m h; exact ⟨h.1, h.2, rfl⟩
      · rintro v w m ⟨hp, rfl, rfl⟩; exact ⟨a - b, 0, rfl, rfl, hp, rfl⟩
    -- then: d = b - a
    · refine (hJ.rule local_write) W _ _ "d" _ (fun m v => hW m "d" v) ?_
      refine (hJ.rule int_binop) W _ (fun v m => Branch (Test a b) true m ∧ v = .int b)
        (fun v w m => Branch (Test a b) true m ∧ v = .int b ∧ w = .int a) _ "-" subV _ _ hsub
        trivial ?_ ?_ ?_
      · refine (hJ.rule local_read) W _ _ "b" ?_
        intro m h; exact ⟨h, (test_pre a b h).1.1.2.2⟩
      · intro v
        refine (hJ.rule local_read) W _ _ "a" ?_
        intro m h; exact ⟨h.1, h.2, (test_pre a b h.1).1.1.2.1⟩
      · rintro v w m ⟨ht, rfl, rfl⟩
        obtain ⟨⟨⟨hr, -, -⟩, -⟩, hneg⟩ := test_pre a b ht
        simp only [decide_eq_true_eq] at hneg
        exact ⟨b, a, rfl, rfl, hr.setLocal _ _,
          b - a, getLocal_setLocal_self hr _ _, by omega, Or.inr rfl⟩
    -- no else: d is already a - b, and a - b ≥ 0
    · intro m h
      obtain ⟨⟨⟨hr, -, -⟩, hd⟩, hneg⟩ := test_pre a b h
      simp only [decide_eq_false_iff_not] at hneg
      exact ⟨hr, a - b, hd, by omega, Or.inl rfl⟩
  -- d
  · refine (hJ.rule seq_one) W _ _ _ ?_
    refine (hJ.rule local_read) W _ _ "d" ?_
    rintro m ⟨-, r, hd, hg⟩
    exact ⟨r, hd, hg⟩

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
