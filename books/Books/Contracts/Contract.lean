import Books.Lib.Invariant

/-!
# Method contracts: what it is for a Ruby method to meet a pre- and postcondition

A contract is written in Ruby, next to the method it describes:

```ruby
sig { params(b: Integer, n: Integer).returns(Integer) }
pre  { |b, n| n >= 0 }
post { |b, n, result| result == b ** n }
def power(b, n) … end
```

`bin/prove-contracts` turns each contract into two Ruby programs over the same
definitions, with the arguments as integer variables `a₀ a₁ …`:

* `pre a`: load the definitions, bind the precondition block's parameters to
  `a`, evaluate its body;
* `post a`: load the definitions, bind the method's arguments to `a`, call the
  method, bind the postcondition block's parameters to `a` and the result, and
  evaluate its body.

The contract holds when, for every `a`, if `pre a` terminates normally with a
truthy value then so does `post a` (`Holds`). That is total correctness: `post a`
terminating normally means the call itself terminated, without raising, without
reaching anything the model does not support, and without getting stuck.

The precondition and the call each run on their own copy of the definitions'
machine, so nothing the precondition does can affect the call. A precondition
that raises or does not terminate accepts no input.

`Preserved.returns` is the inductive-invariant method of `Books/Lib/Invariant.lean`
with a termination measure in place of an exact transition count, which is what a
contract needs: a proof of one has to say that the call terminates, not how long
it takes.
-/
namespace Books.Contracts
open RubyCore RubyCore.Interp Books

/-! ## The statement -/

/-- Ruby truthiness: everything but `false` and `nil`. -/
def Truthy (v : Value) : Prop := v.truthy = true

/-- `program`, run the way `rubycore` runs it, terminates normally with a truthy
    value. -/
def Accepts (program : Expr) : Prop := ∃ v m', Runs program v m' ∧ Truthy v

/-- **A contract holds.** For every input `a`, if the precondition program accepts
    `a` then so does the postcondition program. -/
def Holds {α : Type} (pre post : α → Expr) : Prop :=
  ∀ a, Accepts (pre a) → Accepts (post a)

/-! ## Truthiness -/

@[simp] theorem truthy_bool (b : Bool) : Truthy (.bool b) ↔ b = true := by
  cases b <;> simp [Truthy, Value.truthy]

@[simp] theorem truthy_int (n : Int) : Truthy (.int n) := rfl

@[simp] theorem not_truthy_nil : ¬ Truthy .nil := by simp [Truthy, Value.truthy]

@[simp] theorem truthy_sym (s : String) : Truthy (.sym s) := rfl

@[simp] theorem truthy_ref (o : ObjId) : Truthy (.ref o) := rfl

instance (v : Value) : Decidable (Truthy v) := inferInstanceAs (Decidable (v.truthy = true))

/-! ## A run has one outcome -/

/-- Two normal terminations from the same machine end the same way. -/
theorem _root_.Books.Returns.unique {m m₁ m₂ : Machine} {v w : Value}
    (h₁ : Returns m v m₁) (h₂ : Returns m w m₂) : v = w ∧ m₁ = m₂ := by
  obtain ⟨f, hf⟩ := h₂
  rcases h₁.run_eq f with h | ⟨_, h⟩
  · rw [hf] at h; injection h with hv hm; exact ⟨hv.symm, hm.symm⟩
  · rw [hf] at h; cases h

theorem _root_.Books.Runs.unique {p : Expr} {m₁ m₂ : Machine} {v w : Value}
    (h₁ : Runs p v m₁) (h₂ : Runs p w m₂) : v = w ∧ m₁ = m₂ := by
  obtain ⟨a, ha, ra⟩ := h₁
  obtain ⟨b, hb, rb⟩ := h₂
  rw [ha] at hb; injection hb with hab; subst hab
  exact Returns.unique ra rb

/-- A run from `start p` is a run of `p`. -/
theorem _root_.Books.Runs.of_returns {p : Expr} {v : Value} {m' : Machine}
    (h : Returns (start p) v m') : Runs p v m' := ⟨_, boot_ok p, h⟩

/-- The usual way to establish a run: the kernel runs `k` transitions from the
    start, and the next one finishes the program. -/
theorem _root_.Books.Runs.of_stepN {p : Expr} {k : Nat} {m₁ m' : Machine} {v : Value}
    (h : stepN k (start p) = some m₁) (hd : stepFn m₁ = .done v m') : Runs p v m' :=
  .of_returns (.of_reaches (.of_stepN h) hd)

theorem Accepts.intro {p : Expr} {v : Value} {m' : Machine}
    (h : Runs p v m') (ht : Truthy v) : Accepts p := ⟨v, m', h, ht⟩

/-- What a program that is known to finish with `v` accepts: exactly whether `v`
    is truthy. This is how a precondition hypothesis becomes a fact about the
    inputs: run the precondition program symbolically to its value `v`, and
    `Accepts (pre a)` is `Truthy v`. -/
theorem Accepts.iff_of_runs {p : Expr} {v : Value} {m' : Machine}
    (h : Runs p v m') : Accepts p ↔ Truthy v :=
  ⟨fun ⟨_, _, hr, ht⟩ => (Runs.unique h hr).1 ▸ ht, fun ht => ⟨v, m', h, ht⟩⟩

theorem Accepts.truthy {p : Expr} {v : Value} {m' : Machine}
    (ha : Accepts p) (h : Runs p v m') : Truthy v := (Accepts.iff_of_runs h).1 ha

/-- A program that finishes in a value that is not truthy accepts nothing. -/
theorem Accepts.false_of_runs {p : Expr} {v : Value} {m' : Machine}
    (h : Runs p v m') (hv : ¬ Truthy v) : ¬ Accepts p :=
  fun ha => hv (ha.truthy h)

/-- A normal termination from `m` is one from every machine `m` runs to on the way. -/
theorem _root_.Books.Returns.of_stepN {k : Nat} {m m₁ m' : Machine} {v : Value}
    (h : stepN k m = some m₁) (hr : Returns m v m') : Returns m₁ v m' := by
  induction k generalizing m with
  | zero => simp only [stepN, Option.some.injEq] at h; subst h; exact hr
  | succ k ih =>
    simp only [stepN] at h
    split at h
    · rename_i m₂ hs
      obtain ⟨f, hf⟩ := hr
      cases f with
      | zero => simp [run] at hf
      | succ f => simp only [run, hs] at hf; exact ih h ⟨f, hf⟩
    · exact absurd h (by simp)

/-- A program that reaches a machine whose next transition neither continues nor
    finishes (it raises, gates or is stuck) accepts nothing. -/
theorem Accepts.false_of_stepFn {p : Expr} {k : Nat} {m₁ : Machine}
    (h : stepN k (start p) = some m₁)
    (hs : ∀ v m', stepFn m₁ ≠ .done v m') (hn : ∀ m', stepFn m₁ ≠ .next m') :
    ¬ Accepts p := by
  rintro ⟨v, m', ⟨m₀, hb, hr⟩, _⟩
  rw [boot_ok] at hb; injection hb with hb; subst hb
  obtain ⟨f, hf⟩ := Returns.of_stepN h hr
  cases f with
  | zero => simp [run] at hf
  | succ f =>
    simp only [run] at hf
    split at hf
    · rename_i m₂ he; exact hn m₂ he
    · rename_i v' m₂ he; exact hs v' m₂ he
    all_goals cases hf

/-! ## Total correctness by an invariant with a measure -/

/-- One advance from a cut point: on to another cut point whose measure is
    smaller, or to the end of the program in a state the postcondition accepts.
    Unlike `Books.Advance`, the number of transitions is not part of the claim. -/
inductive Progress (Inv : Nat → Machine → Prop) (Post : Value → Machine → Prop)
    (c : Nat) (m : Machine) : Prop
  /-- `k` transitions reach a machine the invariant holds of with a smaller
      measure. -/
  | step (k c' : Nat) (m' : Machine) (run : stepN k m = some m') (inv : Inv c' m')
      (lt : c' < c)
  /-- `k` transitions and the finishing one end the program in a state the
      postcondition accepts. -/
  | finish (k : Nat) (m₁ : Machine) (v : Value) (m' : Machine) (run : stepN k m = some m₁)
      (done : stepFn m₁ = .done v m') (post : Post v m')

/-- Every machine the invariant holds of makes progress. -/
def Preserved (Inv : Nat → Machine → Prop) (Post : Value → Machine → Prop) : Prop :=
  ∀ c m, Inv c m → Progress Inv Post c m

/-- **An invariant with a measure proves total correctness.** From a machine it
    holds of, the program terminates normally in a state the postcondition
    accepts. -/
theorem Preserved.returns {Inv : Nat → Machine → Prop} {Post : Value → Machine → Prop}
    (h : Preserved Inv Post) {c : Nat} {m : Machine} (hm : Inv c m) :
    ∃ v m', Returns m v m' ∧ Post v m' := by
  induction c using Nat.strongRecOn generalizing m with
  | ind c ih =>
    cases h c m hm with
    | step k c' m' run inv lt =>
      obtain ⟨v, mf, hr, hp⟩ := ih c' lt inv
      obtain ⟨f, hf⟩ := hr
      exact ⟨v, mf, ⟨k + f, by rw [run_of_stepN run]; exact hf⟩, hp⟩
    | finish k m₁ v m' run done post => exact ⟨v, m', .of_reaches (.of_stepN run) done, post⟩

/-- The form a contract proof usually ends in: the postcondition program, from its
    start, satisfies a preserved invariant whose postcondition is truthiness. -/
theorem Accepts.of_preserved {p : Expr} {Inv : Nat → Machine → Prop} {c : Nat}
    (h : Preserved Inv (fun v _ => Truthy v)) (hm : Inv c (start p)) : Accepts p :=
  let ⟨v, m', hr, ht⟩ := h.returns hm
  ⟨v, m', .of_returns hr, ht⟩

/-! ## The link to the desugarer -/

/-- Does `json`, as the desugarer exports it, decode to `program`? A generated
    contract file uses this in a `#guard` to check that its terms are the Ruby
    programs it says they are. -/
def exports (json : String) (program : Expr) : Bool :=
  match Json.parse json with
  | .ok j => (match Decode.program j with | .ok e => e == program | .error _ => false)
  | .error _ => false

end Books.Contracts
