import Books.Contracts.Denotation

/-!
# Contracts with `Array[Integer]` arguments, stated with `denM` and proved

Three methods of one small program, each proved for **every array of integers**, of any
length, in a heap that may hold any other objects after the program's
(`Books.Contracts.Denotation`). Each proof turns `denM (.arrayOf .int)` into "the array
holds `ns.map Value.int` for some `ns : List Int`" (`den_int_array`), and then the kernel
evaluates the call and the postcondition with `ns` and the rest of the heap unknown.

* `ident`: the return value is the argument, `r.equal?(a)`, and an `Array[Integer]`.
* `size`: the return value is `a.length` and an `Integer`. The kernel stops at comparing
  the unknown length with itself; `beq_self_eq_true` finishes.
* `add`: pushes `x` onto `a`. The postcondition runs in the machine the call left, so
  `a.last == x` sees the push. The kernel cannot find the last element of an array of
  unknown length; `Array.back?_push` gives it, and `returns_of_value` carries the run on.
-/

namespace Books.Contracts.DenotationExamples

open RubyCore RubyCore.Interp Books Books.Contracts Books.Contracts.Denotation
open Checker.Soundness (denM arrElems?)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- ```ruby
module Sorting
  def self.ident(a) = a
  def self.size(a) = a.length
  def self.add(a, x) = a.push(x)
end
``` -/
def defs : Expr :=
  RubyCore.Expr.module'
    "Sorting"
    (RubyCore.Expr.seq
      [RubyCore.Expr.defs (RubyCore.Expr.self') "ident" [RubyCore.Param.req "a"]
         (RubyCore.Expr.var (RubyCore.VarKind.lvar) "a"),
       RubyCore.Expr.defs (RubyCore.Expr.self') "size" [RubyCore.Param.req "a"]
         (RubyCore.Expr.send (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "a")) "length" [] none),
       RubyCore.Expr.defs (RubyCore.Expr.self') "add" [RubyCore.Param.req "a", RubyCore.Param.req "x"]
         (RubyCore.Expr.send (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "a")) "push"
           [RubyCore.Expr.var (RubyCore.VarKind.lvar) "x"] none)])

/-- The program's machine, once its definitions have run. -/
def m₀ : Machine := (outcome (after 17 (start defs))).2

/-- `m₀` is where the definitions finish: the program runs, from the booted machine, to it. -/
theorem defs_run : Runs defs (.sym "add") m₀ := by
  have h := Runs.of_outcome (p := defs) (k := 17) (m₁ := after 17 (start defs))
    (by kernel_rfl) (by kernel_rfl)
  have hv : (outcome (after 17 (start defs))).1 = .sym "add" := by kernel_rfl
  rw [hv] at h
  exact h

/-- The contract's world: the program's machine, the array argument holding `xs`, then
any objects `rest`. -/
def W (xs : Array Value) (rest : List RubyCore.Object) : Machine := world m₀ [xs] rest
/-- The array argument. -/
def A : Value := slot m₀ 0
/-- `Sorting.meth(a)`, called in the world. -/
def call1 (meth : String) (xs : Array Value) (rest : List RubyCore.Object) : Machine :=
  bindIn (W xs rest) [argName 0] [A] (callExpr "Sorting" meth 1)

/-! ## `ident`: returns its argument

```ruby
sig { params(a: T::Array[Integer]).returns(T::Array[Integer]) }
post { |a, r| r.equal?(a) }
def self.ident(a) = a
``` -/

def identPost : Expr := .send (some (.var .lvar "r")) "equal?" [.var .lvar "a"] none

/-- The contract, for every array of integers in the world. -/
def IdentStatement : Prop :=
  Denotation.Holds (fun i : Array Value × List RubyCore.Object => W i.1 i.2) (fun _ => [A])
    [.arrayOf .int] (.arrayOf .int) "Sorting" "ident" ["a"] .tru ["a", "r"] identPost

abbrev IC (ns : List Int) (rest : List RubyCore.Object) : Machine :=
  call1 "ident" (ns.map Value.int).toArray rest
abbrev IP (ns : List Int) (rest : List RubyCore.Object) : Machine :=
  bindIn (outcome (after 7 (IC ns rest))).2 ["a", "r"] [A, (outcome (after 7 (IC ns rest))).1] identPost

theorem i0 (ns : List Int) (rest : List RubyCore.Object) :
    stepN 7 (IC ns rest) = some (after 7 (IC ns rest)) := by kernel_rfl
theorem i0_done (ns : List Int) (rest : List RubyCore.Object) :
    stepFn (after 7 (IC ns rest)) =
      .done (outcome (after 7 (IC ns rest))).1 (outcome (after 7 (IC ns rest))).2 := by kernel_rfl
theorem i0_value (ns : List Int) (rest : List RubyCore.Object) :
    (outcome (after 7 (IC ns rest))).1 = A := by kernel_rfl
theorem i0_elems (ns : List Int) (rest : List RubyCore.Object) :
    arrElems? (outcome (after 7 (IC ns rest))).2.heap A = some (ns.map Value.int).toArray := by
  kernel_rfl

theorem ip0 (ns : List Int) (rest : List RubyCore.Object) :
    stepN 5 (IP ns rest) = some (after 5 (IP ns rest)) := by kernel_rfl
theorem ip0_done (ns : List Int) (rest : List RubyCore.Object) :
    stepFn (after 5 (IP ns rest)) =
      .done (outcome (after 5 (IP ns rest))).1 (outcome (after 5 (IP ns rest))).2 := by kernel_rfl
theorem ip0_value (ns : List Int) (rest : List RubyCore.Object) :
    (outcome (after 5 (IP ns rest))).1 = .bool true := by kernel_rfl

/-- **`Sorting.ident` meets its contract**, for every array of integers. -/
theorem ident_holds : IdentStatement := by
  rintro ⟨xs, rest⟩ ⟨hxs, -⟩ -
  obtain ⟨ns, rfl⟩ := den_int_array m₀ xs rest hxs
  refine ⟨_, _, returns_of_outcome (i0 ns rest) (i0_done ns rest), ?_, ?_⟩
  · rw [i0_value]; exact den_of_ints ns (i0_elems ns rest)
  · refine ⟨_, _, returns_of_outcome (ip0 ns rest) (ip0_done ns rest), ?_⟩
    rw [ip0_value, truthy_bool]

/-! ## `size`: an array's length

```ruby
sig { params(a: T::Array[Integer]).returns(Integer) }
post { |a, r| r == a.length }
def self.size(a) = a.length
``` -/

def sizePost : Expr :=
  .send (some (.var .lvar "r")) "==" [.send (some (.var .lvar "a")) "length" [] none] none

def SizeStatement : Prop :=
  Denotation.Holds (fun i : Array Value × List RubyCore.Object => W i.1 i.2) (fun _ => [A])
    [.arrayOf .int] .int "Sorting" "size" ["a"] .tru ["a", "r"] sizePost

abbrev SC (ns : List Int) (rest : List RubyCore.Object) : Machine :=
  call1 "size" (ns.map Value.int).toArray rest
abbrev SP (ns : List Int) (rest : List RubyCore.Object) : Machine :=
  bindIn (outcome (after 9 (SC ns rest))).2 ["a", "r"] [A, (outcome (after 9 (SC ns rest))).1] sizePost

theorem s0 (ns : List Int) (rest : List RubyCore.Object) :
    stepN 9 (SC ns rest) = some (after 9 (SC ns rest)) := by kernel_rfl
theorem s0_done (ns : List Int) (rest : List RubyCore.Object) :
    stepFn (after 9 (SC ns rest)) =
      .done (outcome (after 9 (SC ns rest))).1 (outcome (after 9 (SC ns rest))).2 := by kernel_rfl
theorem s0_value (ns : List Int) (rest : List RubyCore.Object) :
    (outcome (after 9 (SC ns rest))).1 = .int ns.length := by
  have : (outcome (after 9 (SC ns rest))).1 = .int (ns.map Value.int).toArray.size := by kernel_rfl
  simpa using this
theorem sp0 (ns : List Int) (rest : List RubyCore.Object) :
    stepN 7 (SP ns rest) = some (after 7 (SP ns rest)) := by kernel_rfl
theorem sp0_done (ns : List Int) (rest : List RubyCore.Object) :
    stepFn (after 7 (SP ns rest)) =
      .done (outcome (after 7 (SP ns rest))).1 (outcome (after 7 (SP ns rest))).2 := by kernel_rfl
theorem sp0_value (ns : List Int) (rest : List RubyCore.Object) :
    (outcome (after 7 (SP ns rest))).1 =
      .bool (((ns.map Value.int).toArray.size : Int) == ((ns.map Value.int).toArray.size : Int)) := by
  kernel_rfl

/-- **`Sorting.size` meets its contract**, for every array of integers. -/
theorem size_holds : SizeStatement := by
  rintro ⟨xs, rest⟩ ⟨hxs, -⟩ -
  obtain ⟨ns, rfl⟩ := den_int_array m₀ xs rest hxs
  refine ⟨_, _, returns_of_outcome (s0 ns rest) (s0_done ns rest), ?_, ?_⟩
  · rw [s0_value]; exact den_int _
  · refine ⟨_, _, returns_of_outcome (sp0 ns rest) (sp0_done ns rest), ?_⟩
    rw [sp0_value, truthy_bool, beq_self_eq_true]

/-! ## `add`: push onto the argument

```ruby
sig { params(a: T::Array[Integer], x: Integer).returns(T::Array[Integer]) }
post { |a, x, r| r.equal?(a) && a.last == x }
def self.add(a, x) = a.push(x)
```

The postcondition runs in the machine the call left, so `a.last` is the element `add`
pushed. -/

def addPost : Expr :=
  .seq [.vasgn .lvar "__dt_t1" (.send (some (.var .lvar "r")) "equal?" [.var .lvar "a"] none),
    .if' (.var .lvar "__dt_t1")
      (.send (some (.send (some (.var .lvar "a")) "last" [] none)) "==" [.var .lvar "x"] none)
      (some (.var .lvar "__dt_t1"))]

def AddStatement : Prop :=
  Denotation.Holds (fun i : Array Value × List RubyCore.Object × Value => W i.1 i.2.1)
    (fun i => [A, i.2.2])
    [.arrayOf .int, .int] (.arrayOf .int) "Sorting" "add" ["a", "x"] .tru ["a", "x", "r"] addPost

abbrev AC (ns : List Int) (rest : List RubyCore.Object) (n : Int) : Machine :=
  bindIn (W (ns.map Value.int).toArray rest) [argName 0, argName 1] [A, .int n]
    (callExpr "Sorting" "add" 2)

abbrev AP (ns : List Int) (rest : List RubyCore.Object) (n : Int) : Machine :=
  bindIn (outcome (after 13 (AC ns rest n))).2 ["a", "x", "r"]
    [A, .int n, (outcome (after 13 (AC ns rest n))).1] addPost

theorem a0 (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    stepN 13 (AC ns rest n) = some (after 13 (AC ns rest n)) := by kernel_rfl
theorem a0_done (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    stepFn (after 13 (AC ns rest n)) =
      .done (outcome (after 13 (AC ns rest n))).1 (outcome (after 13 (AC ns rest n))).2 := by
  kernel_rfl
theorem a0_value (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    (outcome (after 13 (AC ns rest n))).1 = A := by kernel_rfl
theorem a0_elems (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    arrElems? (outcome (after 13 (AC ns rest n))).2.heap A =
      some ((ns.map Value.int).toArray.push (.int n)) := by
  kernel_rfl

theorem ap0 (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    stepN 16 (AP ns rest n) = some (after 16 (AP ns rest n)) := by kernel_rfl
/-- After 16 transitions the postcondition holds `a.last`, where `a` is the array as `add`
left it. The kernel cannot find the last element of an array of unknown length, and
`Array.back?_push` can. -/
theorem ap0_ctl (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    (after 16 (AP ns rest n)).ctl =
      .value ((((ns.map Value.int).toArray.push (.int n)).back?).getD .nil) := by
  kernel_rfl

abbrev AQ (ns : List Int) (rest : List RubyCore.Object) (n : Int) : Machine :=
  withValue (after 16 (AP ns rest n)) (.int n)

theorem aq0 (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    stepN 4 (AQ ns rest n) = some (after 4 (AQ ns rest n)) := by kernel_rfl
theorem aq0_done (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    stepFn (after 4 (AQ ns rest n)) =
      .done (outcome (after 4 (AQ ns rest n))).1 (outcome (after 4 (AQ ns rest n))).2 := by
  kernel_rfl
theorem aq0_value (ns : List Int) (rest : List RubyCore.Object) (n : Int) :
    (outcome (after 4 (AQ ns rest n))).1 = .bool (n == n) := by kernel_rfl

/-- **`Sorting.add` meets its contract**, for every array of integers and integer. -/
theorem add_holds : AddStatement := by
  rintro ⟨xs, rest, x⟩ ⟨hxs, hx, -⟩ -
  obtain ⟨ns, rfl⟩ := den_int_array m₀ xs rest hxs
  obtain ⟨n, rfl⟩ : ∃ n, x = .int n := by
    cases x <;> simp_all [denM, Checker.Soundness.isIntV]
  refine ⟨_, _, returns_of_outcome (a0 ns rest n) (a0_done ns rest n), ?_, ?_⟩
  · rw [a0_value]
    exact den_of_ints (ns ++ [n]) (by rw [a0_elems]; simp)
  · refine ⟨_, _, returns_of_value (ap0 ns rest n) (ap0_ctl ns rest n)
      (by rw [Array.back?_push, Option.getD_some])
      (returns_of_outcome (aq0 ns rest n) (aq0_done ns rest n)), ?_⟩
    rw [aq0_value, truthy_bool, beq_self_eq_true]

/-- info: 'Books.Contracts.DenotationExamples.ident_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ident_holds

/-- info: 'Books.Contracts.DenotationExamples.size_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms size_holds

/-- info: 'Books.Contracts.DenotationExamples.add_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_holds

end Books.Contracts.DenotationExamples
