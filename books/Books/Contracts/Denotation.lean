import Books.Contracts.Contract
import Books.TypeSoundness.Denotation.Den

/-!
# Contracts stated with the type-soundness book's `denM`

`Books.Contracts.Contract` states a contract by quantifying over the leaf values the
arguments are built from: an `Integer` or `String` argument is a variable, and an object is
`K.new(…)` of variables. Each run starts from a freshly booted machine. That cannot express
an argument whose shape is not fixed, such as an array of any length, and the
postcondition cannot see how the call changed its arguments.

This file states a contract the way the type-soundness book reads a type:

```
∀ machine m in the contract's world, ∀ arguments a with denM τᵢ m aᵢ,
  pre accepts at m  →
  ∃ v m', the call returns v, leaving m', ∧ denM τᵣ m' v ∧ post accepts at m'
```

* **Arguments are any values of their `sig` types** (`denM`), read off the machine they are
  passed in. An `Array[Integer]` argument is an array of any length.
* **The postcondition runs in the machine the call left.** It sees the arguments as the call
  left them, so it can say that a method changed one.
* **The return type is a fact proved in Lean** (`denM τᵣ m' v`), not a check run in Ruby.
* **Termination**: the call must return, so this is total correctness, as before.

## The world: which machines

The book's own soundness theorem quantifies over every machine satisfying `StateOk`.
Proving a contract from an arbitrary machine would need a lemma for every transition, so
a contract here quantifies over a narrower family that the kernel can still evaluate:

* the **program's machine** `m₀`, after its definitions have run, which is concrete;
* then **one object per object argument**, at the first free ids, in argument order. An
  array argument is an ordinary `Array` (`arrayObj`: class `Array`, no singleton class,
  no instance variables, not frozen) whose elements are arbitrary. An instance argument
  is an ordinary instance of its class (`instObj`) whose fields, the ones the type checker
  proved `initialize` sets, hold arbitrary values. Which object an argument is placed as
  is read off its type;
* then **any objects at all** (`rest`), which the elements and fields may refer to.

Because `m₀`'s objects come first and the unknown parts come after them, the kernel
reduces every read of the program's classes and methods, and every read of an argument,
to a concrete answer: `Heap.get` on `m₀`'s objects ++ unknown objects peels the known prefix.
Within that family the statement is general: the array's length and elements are
unknown, and so is every other object.

What it leaves out, said plainly: one argument with a singleton class or other instance
variables, two arguments that are the same object, and a program state other than "just
after the definitions ran". An argument somewhere other than the first free ids cannot
be had from a renaming lemma (runs from heaps that differ by a permutation of fresh ids
agree up to that permutation), because no such lemma holds of the model:
`Object#inspect` writes an object's id into a String (`fakeAddr`), so a program can tell
two placements apart. A contract's statement is instead stated for any placement of its
arguments (`Placement.lean`), and proved for every fresh, distinct ids when its proof
never needs to know them.
-/

namespace Books.Contracts.Denotation

open RubyCore RubyCore.Interp Books Books.Contracts Checker.Soundness

set_option autoImplicit false

/-! ## Machines -/

/-- `m`, with the objects `extra` allocated after its own. The heap is written as the list
`m`'s objects ++ `extra` so that the kernel can read `m`'s objects when `extra` is unknown. -/
def grow (m : Machine) (extra : List RubyCore.Object) : Machine :=
  { m with heap := { m.heap with objs := ⟨m.heap.objs.toList ++ extra⟩ } }

/-- An ordinary `Array` holding `xs`. -/
def arrayObj (xs : Array Value) : RubyCore.Object := { klass := Boot.arrayId, payload := .arr xs }

/-- **The contract's world**: the program's machine `m₀`, then the object arguments'
objects (`args`), then any objects at all. -/
def world (m₀ : Machine) (args rest : List RubyCore.Object) : Machine :=
  grow m₀ (args ++ rest)

/-- The `i`-th object argument: the `i`-th object after `m₀`'s. -/
def slot (m₀ : Machine) (i : Nat) : Value := .ref (m₀.heap.objs.size + i)

/-- The class named `n` in `m`, as the type-soundness book resolves a class name
(`classNamed?`); `0` if none. -/
def classIdOf (m : Machine) (n : String) : ObjId := (classNamed? m.heap n).getD 0

/-- An ordinary instance of class `k` whose instance variables are `ivars`, newest
first, as the model's `bindIvar` adds them. An object argument is placed in the
world this way, among the object arguments, with the fields the type checker proved
`initialize` sets (`Books/Contracts/CheckedTypes.lean`) holding unknown values. -/
def instObj (k : ObjId) (ivars : List (String × Value)) : RubyCore.Object :=
  { klass := k, ivars := ivars }

/-- `body`, run in machine `m` from a fresh top-level frame where `names` are bound to
`args`. As in the type-soundness book's `applyIn`, the frame is pushed, never written
over, so every frame a value in `m` refers to still resolves. `kont := []` makes the
body's value the machine's result. -/
def bindIn (m : Machine) (names : List String) (args : List Value) (body : Expr) : Machine :=
  let fr : Frame :=
    { self := .ref Boot.mainId, defmod := Boot.objectId, kind := .toplevel,
      cref := [Boot.objectId], locals := names.zip args }
  { m with ctl := .eval body, kont := [], stack := [m.frames.size], frames := m.frames.push fr }

/-- The local the `i`-th argument of a call is bound to. Prefixed so it cannot be one of
the program's own names. -/
def argName (i : Nat) : String := s!"__contract_a{i}"

/-- The locals a call's arguments are bound to. -/
def argNames (n : Nat) : List String := (List.range n).map argName

/-- `Owner.meth(a₀, …)`, with each argument read from its local. A generated statement
takes its call from the desugarer instead; this is the same term for a plain constant
`Owner`. -/
def callExpr (owner meth : String) (n : Nat) : Expr :=
  .send (some (.const owner)) meth ((argNames n).map (fun x => .var .lvar x)) none

/-- **The call returns `v`, leaving `m'`**: `call`, run in `m` with `args` bound to
`argNames`, terminates normally. -/
def CallReturns (m : Machine) (call : Expr) (args : List Value) (v : Value) (m' : Machine) :
    Prop :=
  Books.Returns (bindIn m (argNames args.length) args call) v m'

/-- **A condition accepts at `m`**: its body, run in `m` with its block parameters bound
to `args`, terminates normally with a truthy value. -/
def AcceptsAt (m : Machine) (params : List String) (args : List Value) (body : Expr) : Prop :=
  ∃ v m', Books.Returns (bindIn m params args body) v m' ∧ Truthy v

/-- Each argument is a value of its type, at `m`, and there is one argument per type. -/
def Typed (m : Machine) : List Checker.Ty → List Value → Prop
  | [], [] => True
  | τ :: τs, a :: as => denM τ m a ∧ Typed m τs as
  | _, _ => False

/-- **A contract holds at machine `m` for arguments `args`.** If each argument is a value
of its `sig` type and the precondition accepts, then the call returns a value of the
return type, and the postcondition, run in the machine the call left with the arguments
and the result bound, accepts. A contract's statement says this for every machine of
its world. -/
def HoldsAt (m : Machine) (args : List Value) (params : List Checker.Ty) (ret : Checker.Ty)
    (call : Expr) (preParams : List String) (pre : Expr) (postParams : List String)
    (post : Expr) : Prop :=
  Typed m params args → AcceptsAt m preParams args pre →
    ∃ v m', CallReturns m call args v m' ∧ denM ret m' v ∧ AcceptsAt m' postParams (args ++ [v]) post

/-! ## Terms from programs

A condition's body is stated from a whole program the desugarer reads, `x = nil` for
each of its parameters and then the body, so that the desugarer reads the parameters as
locals. `body n` drops the `n` assignments again. -/

/-- `e` without its first `n` statements. -/
def body (n : Nat) : Expr → Expr
  | .seq es => match es.drop n with
    | [e] => e
    | es => .seq es
  | e => e

/-- The machine the program `p` finishes in, from the booted machine, within `fuel`
transitions; `default` if it does not finish. -/
def finished (fuel : Nat) (p : Expr) : Machine := (outcome (walk fuel 0 (start p)).2).2

/-- Does `p` finish normally within `fuel` transitions? A statement checks this of its
definitions, so that its world is not built from `default`. -/
def finishes (fuel : Nat) (p : Expr) : Bool :=
  match stepFn (walk fuel 0 (start p)).2 with
  | .done _ _ => true
  | _ => false

/-! ## The world's arrays -/

theorem grow_get_left (m : Machine) (extra : List RubyCore.Object) (o : Nat)
    (ho : o < m.heap.objs.size) : (grow m extra).heap.get o = m.heap.get o := by
  have ho' : o < m.heap.objs.toList.length := by simpa using ho
  simp only [grow, Heap.get, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_append_left ho', Array.getElem?_toList]

theorem grow_get_right (m : Machine) (extra : List RubyCore.Object) (i : Nat) :
    (grow m extra).heap.get (m.heap.objs.size + i) = extra.getD i default := by
  simp [grow, Heap.get, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_append_right]

/-- The `i`-th object argument is the `i`-th object of `args`. -/
theorem world_slot (m₀ : Machine) (args rest : List RubyCore.Object)
    (i : Nat) (hi : i < args.length) :
    (world m₀ args rest).heap.get (m₀.heap.objs.size + i) = args[i] := by
  rw [world, grow_get_right, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  simp [List.getElem?_eq_getElem hi]

/-- An array whose elements are all integers is the array of some list of integers. -/
theorem ints_of_den {xs : Array Value} {m : Machine} (h : ∀ x ∈ xs, denM .int m x) :
    ∃ ns : List Int, xs = (ns.map Value.int).toArray := by
  obtain ⟨l⟩ := xs
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨ns, hns⟩ := ih (fun y hy => h y (by simp_all))
    have hx := h x (by simp)
    simp only [denM] at hx
    cases x <;> simp [isIntV] at hx
    case int n => exact ⟨n :: ns, by simp_all⟩

/-- **What `denM (.arrayOf .int)` says about an array argument**: its elements are some
list of integers. This is how a proof turns the typed statement into one the kernel can
evaluate, with the list as the only unknown. -/
theorem den_int_array (m₀ : Machine) (xs : Array Value) (rest : List RubyCore.Object)
    (h : denM (.arrayOf .int) (world m₀ [arrayObj xs] rest) (slot m₀ 0)) :
    ∃ ns : List Int, xs = (ns.map Value.int).toArray := by
  obtain ⟨ys, hys, hall⟩ : ∃ ys, arrElems? (world m₀ [arrayObj xs] rest).heap (slot m₀ 0) =
      some ys ∧ ∀ x ∈ ys, denM .int (world m₀ [arrayObj xs] rest) x := by
    simpa only [denM] using h
  have hg : (world m₀ [arrayObj xs] rest).heap.get (m₀.heap.objs.size + 0) = arrayObj xs :=
    world_slot m₀ [arrayObj xs] rest 0 (by simp)
  simp only [slot, arrElems?] at hys
  rw [hg] at hys
  simp only [arrayObj, Option.some.injEq] at hys
  exact ints_of_den (m := world m₀ [arrayObj xs] rest) (hys ▸ hall)

/-- The converse: an array of integers is an `Array[Integer]`, at every machine whose heap
holds it. -/
theorem den_of_ints {m : Machine} {v : Value} (ns : List Int)
    (h : arrElems? m.heap v = some (ns.map Value.int).toArray) : denM (.arrayOf .int) m v := by
  simp only [denM]
  refine ⟨_, h, fun x hx => ?_⟩
  simp only [List.mem_toArray, List.mem_map] at hx
  obtain ⟨n, -, rfl⟩ := hx
  simp [isIntV]

/-- An integer is an `Integer` at every machine. -/
theorem den_int {m : Machine} (n : Int) : denM .int m (.int n) := by simp [denM, isIntV]

/-- A value of a union type has one of its two types. `denM` is defined by mutual
recursion, so `left` and `right` do not see through it; rewrite with this first. -/
theorem den_union {σ τ : Checker.Ty} {m : Machine} {v : Value} :
    denM (.union σ τ) m v ↔ denM σ m v ∨ denM τ m v := by
  simp only [denM]

/-- A value of a `T.nilable` type is `nil` or has the inner type. -/
theorem den_nilable {τ : Checker.Ty} {m : Machine} {v : Value} :
    denM (.nilable τ) m v ↔ v = .nil ∨ denM τ m v := by
  simp only [denM]
  cases v <;> simp [isNilV]

/-! ## Objects the method creates

An object a method creates, such as a String literal it returns, is allocated at the
heap's next free id. In a world with an unknown `rest`, that id is
`m₀.heap.objs.size + args.length + rest.length`, which the kernel cannot compute, so it cannot
read the object back. These lemmas read it back from `Heap.alloc` instead: state the
call's heap as `(h.alloc o).2` and its result as `.ref (h.alloc o).1` (each by
`kernel_rfl`, with `h` the heap before the allocation), then rewrite. -/

/-- An allocated object reads back as itself. -/
theorem get_alloc (h : Heap) (o : RubyCore.Object) : (h.alloc o).2.get (h.alloc o).1 = o := by
  simp [Heap.alloc, Heap.get]

/-- `is_a?` of an allocated object, by its class alone. The right side no longer reads the
new id, so the kernel can evaluate it (`kernel_rfl`) when the class hierarchy is in the
known part of the heap. -/
theorem isAName_alloc (h : Heap) (o : RubyCore.Object) (n : String) :
    isAName (h.alloc o).2 (.ref (h.alloc o).1) n =
      match classNamed? (h.alloc o).2 n with
      | some k => (ancestors (h.alloc o).2 (o.eigen.getD o.klass)).contains k
      | none => false := by
  simp only [isAName, isA, classOf, get_alloc]
  cases o.eigen <;> rfl

/-! ## Comparing an array with itself

`a == a` on an Array goes through `Builtins.run`'s gates first: a check for byte strings
and one for Complex values that could hide a user `==`, each of which reads every element.
For an array of unknown length the kernel cannot finish those reads. -/

/-- No element of an array of Integers is a Complex value. -/
theorem complexEqualityImpure_ints (h : Heap) (k : Nat) (ns : List Int) :
    (ns.map Value.int).toArray.any (Builtins.complexEqualityImpure h (k + 1)) = false := by
  have e : ∀ n : Int, Builtins.complexEqualityImpure h (k + 1) (.int n) = false := fun _ => rfl
  simp [List.any_map, Function.comp_def, e]

/-- **An array of Integers is `==` to itself**, at any machine and any length. Use it when a
run stops at the `Array#==` builtin (`stepFn` of that machine reduces to a `Builtins.run
"Array#==" …` application). -/
theorem array_eq_self (m : Machine) (i : Nat) (ns : List Int)
    (hp : (m.heap.get i).payload = .arr (ns.map Value.int).toArray) :
    Builtins.run "Array#==" (.ref i) [.ref i] m = .ok (.bool true) m := by
  have hu : Builtins.unrepresentableByteStr m.heap (.ref i) = false := by
    simp [Builtins.unrepresentableByteStr, Builtins.strPayload?, hp]
  have hc : Builtins.complexEqualityImpure m.heap 100 (.ref i) = false := by
    simp only [Builtins.complexEqualityImpure, hp]; exact complexEqualityImpure_ints _ _ _
  have hd : Builtins.runObjects "Array#==" (.ref i) [.ref i] m =
      Builtins.runCollections "Array#==" (.ref i) [.ref i] m := by kernel_rfl
  have hv : valueEq m.heap (.ref i) (.ref i) = true := by
    simp [valueEq, reprFuel, valueEqFuel, complexPayload?, rationalPayload?, hp]
  have hcol : Builtins.runCollections "Array#==" (.ref i) [.ref i] m =
      match Builtins.arrPayload? m.heap (.ref i), Builtins.arrPayload? m.heap (.ref i) with
      | some _, some _ => .ok (.bool (valueEq m.heap (.ref i) (.ref i))) m
      | _, _ => .ok (.bool false) m := by kernel_rfl
  simp only [Builtins.run, List.any_cons, List.any_nil, hu, hc, Bool.or_false, Bool.and_false,
    if_false, Bool.false_eq_true, hd, hcol]
  simp only [Builtins.arrPayload?, hp, hv]
  have hz : Builtins.zeroArgBids.contains "Array#==" = false := by decide
  have hdup : (Builtins.dupBids.contains "Array#==" || Builtins.cloneBids.contains "Array#==") =
      false := by decide
  simp only [hz, hdup, Bool.false_and, Bool.false_eq_true, if_false]

/-! ## Establishing runs -/

/-- `m`, holding the value `v` in place of whatever it held. -/
def withValue (m : Machine) (v : Value) : Machine := { m with ctl := .value v }

/-- **Carrying on past a value the kernel cannot compute.** The kernel runs `k` transitions
to `m₁`, which holds a value it cannot reduce, such as the last element of an array of
unknown length. Once a proof has shown what that value is, the run continues from `m₁`
holding the simpler value. -/
theorem returns_of_value {m m₁ m' : Machine} {k : Nat} {u w r : Value}
    (h : stepN k m = some m₁) (hc : m₁.ctl = .value u) (hu : u = w)
    (hr : Books.Returns (withValue m₁ w) r m') : Books.Returns m r m' := by
  have : m₁ = withValue m₁ w := by
    subst hu; cases m₁; simp_all [withValue]
  obtain ⟨f, hf⟩ := hr
  refine ⟨k + f, ?_⟩
  rw [run_of_stepN h, this]
  exact hf

end Books.Contracts.Denotation
