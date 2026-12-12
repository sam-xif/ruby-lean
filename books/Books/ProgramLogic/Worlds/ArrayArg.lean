import Books.ProgramLogic.Worlds.HeapWorld
import Books.ProgramLogic.Builtin
import Books.Contracts.Denotation

/-!
# An array argument after a known heap

A typed contract's world (`Books/Contracts/Denotation.lean`) is a known machine,
then one ordinary Array per array argument, then any objects. In the heap world
`HeapWorld H₀` the first array argument is the object right after `H₀`'s, at
`s = .ref H₀.objs.size`. `ArrAtIn H₀ xs` says it holds `xs`; its revision, which
every write bumps, is left unknown.

The specifications here are proved for any `H₀`, each from one dispatch fact that
a world evaluates in the kernel for its own `H₀`. Proving them once, with `H₀` a
variable, keeps the kernel from rebuilding a concrete `H₀` when it checks each one.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Books.Contracts.Denotation

/-- An ordinary Array holding `xs`, written `k` times. -/
def arrObj (xs : Array Value) (k : Nat) : RubyCore.Object := { arrayObj xs with revision := k }

/-- The first object after `H₀`'s is an ordinary Array holding `xs`. -/
def ArrAtIn (H₀ : Heap) (xs : Array Value) : Assn := fun m =>
  ∃ k rest, m.heap = grownHeap H₀ (arrObj xs k :: rest)

/-- `m`, with the array argument after `H₀` holding `xs`, written `k` times, then `rest`. -/
abbrev withArr (H₀ : Heap) (m : Machine) (xs : Array Value) (k : Nat)
    (rest : List RubyCore.Object) : Machine :=
  { m with heap := grownHeap H₀ (arrObj xs k :: rest) }

theorem grownHeap_get_size (H₀ : Heap) (o : RubyCore.Object) (rest : List RubyCore.Object) :
    (grownHeap H₀ (o :: rest)).get H₀.objs.size = o := by
  simp [grownHeap, Heap.get, Array.getD_eq_getD_getElem?, List.getElem?_append_right]

/-- The array argument's elements, as `denM` reads them. -/
theorem arrElems_arrAtIn {H₀ : Heap} {xs : Array Value} {m : Machine} (h : ArrAtIn H₀ xs m) :
    Checker.Soundness.arrElems? m.heap (.ref H₀.objs.size) = some xs := by
  obtain ⟨k, rest, he⟩ := h
  simp [Checker.Soundness.arrElems?, he, grownHeap_get_size, arrObj, arrayObj]

/-! ## A typed contract's world, for any known machine `m₀` -/

/-- The first array argument's elements, at its `slot`. -/
theorem arrElems_slot {m₀ m : Machine} {xs : Array Value} (h : ArrAtIn m₀.heap xs m) :
    Checker.Soundness.arrElems? m.heap (slot m₀ 0) = some xs :=
  arrElems_arrAtIn h

theorem RootClean.world {m₀ : Machine} (h : Checker.Soundness.RootClean m₀)
    (arrays : List (Array Value)) (rest : List RubyCore.Object) :
    Checker.Soundness.RootClean (world m₀ arrays rest) := h

theorem HeapWorld.world (m₀ : Machine) (arrays : List (Array Value))
    (rest : List RubyCore.Object) : HeapWorld m₀.heap (idle (world m₀ arrays rest)) :=
  ⟨_, rfl⟩

theorem ArrAtIn.world (m₀ : Machine) (xs : Array Value) (rest : List RubyCore.Object) :
    ArrAtIn m₀.heap xs (idle (world m₀ [xs] rest)) :=
  ⟨0, rest, rfl⟩

section
variable {H₀ : Heap} {s : Value}

/-- `s.push(n)`, for an Integer `n`: the array gains `n`, and the call answers it. The
    ghost is the elements before and `n`. -/
theorem push_spec_of
    (h : ∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)
      (rest : List RubyCore.Object) (n : Int),
      Interp.invoke (withArr H₀ m xs k rest) s site "push" [.int n] none [] =
        .next { withArr H₀ m (xs ++ #[.int n]) (k + 1) rest with ctl := .value s }) :
    Spec (HeapWorld H₀) "push" (Array Value × Int)
      (fun g r args m => r = s ∧ args = [.int g.2] ∧ ArrAtIn H₀ g.1 m)
      (fun g _ _ v m => v = s ∧ ArrAtIn H₀ (g.1 ++ #[.int g.2]) m) := by
  refine spec_of_step fun g m site r args _ ⟨hr, ha, k, rest, he⟩ => ?_
  subst r args
  refine ⟨s, grownHeap H₀ (arrObj (g.1 ++ #[.int g.2]) (k + 1) :: rest), ?_,
    ⟨_, rfl⟩, rfl, k + 1, rest, rfl⟩
  rw [eq_withHeap (m := m) he]
  exact h m site g.1 k rest g.2

/-- A method of no arguments that answers `f xs` and changes nothing. The ghost is
    the elements and the caller's frames, which the call leaves as they were. -/
theorem reader_spec_of {meth : String} {f : Array Value → Value}
    (h : ∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)
      (rest : List RubyCore.Object),
      Interp.invoke (withArr H₀ m xs k rest) s site meth [] none [] =
        .next { withArr H₀ m xs k rest with ctl := .value (f xs) }) :
    Spec (HeapWorld H₀) meth (Array Value × Array Frame)
      (fun g r args m => r = s ∧ args = [] ∧ ArrAtIn H₀ g.1 m ∧ m.frames = g.2)
      (fun g _ _ v m => v = f g.1 ∧ ArrAtIn H₀ g.1 m ∧ m.frames = g.2) := by
  refine spec_of_step fun g m site r args _ ⟨hr, ha, ⟨k, rest, he⟩, hf⟩ => ?_
  subst r args
  refine ⟨_, grownHeap H₀ (arrObj g.1 k :: rest), ?_, ⟨_, rfl⟩, rfl, ⟨k, rest, rfl⟩, hf⟩
  rw [eq_withHeap (m := m) he]
  exact h m site g.1 k rest

/-- `s.meth(s)` answers `v` and changes nothing, as `equal?` does. The ghost is as
    for `reader_spec_of`. -/
theorem self_arg_spec_of {meth : String} {v : Value}
    (h : ∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)
      (rest : List RubyCore.Object),
      Interp.invoke (withArr H₀ m xs k rest) s site meth [s] none [] =
        .next { withArr H₀ m xs k rest with ctl := .value v }) :
    Spec (HeapWorld H₀) meth (Array Value × Array Frame)
      (fun g r args m => r = s ∧ args = [s] ∧ ArrAtIn H₀ g.1 m ∧ m.frames = g.2)
      (fun g _ _ w m => w = v ∧ ArrAtIn H₀ g.1 m ∧ m.frames = g.2) := by
  refine spec_of_step fun g m site r args _ ⟨hr, ha, ⟨k, rest, he⟩, hf⟩ => ?_
  subst r args
  refine ⟨_, grownHeap H₀ (arrObj g.1 k :: rest), ?_, ⟨_, rfl⟩, rfl, ⟨k, rest, rfl⟩, hf⟩
  rw [eq_withHeap (m := m) he]
  exact h m site g.1 k rest

end

end Books.ProgramLogic
