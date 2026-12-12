import Books.ProgramLogic.Examples.ListsAdd.World
import Books.ProgramLogic.Tactic.DeriveTriple
import Books.ProgramLogic.Contract

/-!
# `Lists.add`'s contract, through the logic

```ruby
sig { params(arr: T::Array[Integer], x: Integer).returns(T::Array[Integer]) }
pre  { true }
post { r.equal?(a) && a.last == x }
def self.add(arr, x)
  arr.push(x)
end
```

The statement is the one `bin/prove-contracts` wrote for the contract,
`Books.Contracts.Proved.ListsAdd.Statement`, which that file proves by running the
programs in the kernel. Here it is proved from triples:

1. `add_spec`: `Lists.add`'s specification, from a derivation of its body
   (`add_body`) and `spec_of_body`;
2. one derivation per program of the contract: the precondition (`true`), the call
   `Lists.add(a0, a1)` (which uses `add_spec`), and the postcondition (which uses the
   builtins' specifications from `World.lean`);
3. `holdsAt_of_triples` puts them together.

Each derivation is `derive_triple`, and what is left is its verification condition.
-/
set_option autoImplicit false
namespace Books.ProgramLogic.Examples.ListsAdd
open RubyCore Books Books.ProgramLogic Books.Contracts.Denotation Checker.Soundness
open Books.Contracts.Proved.ListsAdd (pre preProgram callProgram post postProgram Statement)

/-! ## `Lists.add` -/

/-- What `Lists.add` needs: the array argument holds `g.1`, and `x` is the integer
    `g.2`. -/
def AddPre (g : Array Value × Int) (args : List Value) : Assn := fun m =>
  args = [arr, .int g.2] ∧ ArrAt g.1 m

/-- What it gives: the array argument, which now ends with `g.2`. -/
def AddPost (g : Array Value × Int) (_ : List Value) : Post := fun v m =>
  v = arr ∧ ArrAt (g.1 ++ #[.int g.2]) m

theorem add_body (g : Array Value × Int) (args : List Value) :
    Derivable registry W (fun m => Entered ["arr", "x"] args m ∧ AddPre g args m) addBody
      (AddPost g args) := by
  have := push_spec
  derive_triple
  rintro m ⟨⟨-, hb⟩, rfl, hA⟩
  obtain ⟨ha, hx, -⟩ := hb
  exact ⟨g, ⟨ha, by rw [hx], hA⟩, fun _ _ _ h => h⟩

theorem add_spec : Spec W "add" (Array Value × Int)
    (fun g v args m => v = listsV ∧ AddPre g args m) (fun g _ args => AddPost g args) :=
  spec_of_body (HeapWorld.frameFree _) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (by decide) add_entry (fun _ _ _ h => by rw [h.1]; rfl)
    (fun g args => (add_body g args).sound)

/-! ## The contract's programs -/

/-- What the call leaves: its result is the array argument, which holds the
    integers `ns` and then `x`. -/
def Result (x : Value) : Post := fun v m =>
  ∃ (ns : List Int) (n : Int), x = .int n ∧ v = arr ∧ ArrAt ((ns ++ [n]).map Value.int).toArray m

theorem pre_derivable (I : Assn) (args : List Value) :
    Derivable registry W (fun m => Entered ["arr", "x"] args m ∧ I m) pre
      (fun v _ => v.truthy = true → True) := by
  simp only [pre, preProgram, body, List.drop]
  derive_triple

theorem call_derivable (ns : List Int) (n : Int) :
    Derivable registry W
      (fun m => TopLevel m ∧ Entered (argNames 2) [arr, .int n] m ∧
        ArrAt (ns.map Value.int).toArray m)
      Books.Contracts.Proved.ListsAdd.call (Result (.int n)) := by
  have := lists_const
  have := add_spec
  simp only [Books.Contracts.Proved.ListsAdd.call, callProgram, body, List.drop]
  derive_triple
  rintro m ⟨htop, ⟨-, ha, hx, -⟩, hA⟩
  refine ⟨htop, ((ns.map Value.int).toArray, n), ⟨rfl, ?_, hA⟩, ?_⟩
  · simp only [List.cons.injEq, and_true]; exact ⟨ha, hx⟩
  · rintro w m' - ⟨rfl, hA'⟩
    exact ⟨ns, n, rfl, rfl, by simpa using hA'⟩

theorem post_derivable (x r : Value) :
    Derivable registry W (fun m => Entered ["a", "x", "r"] [arr, x, r] m ∧ Result x r m)
      post (fun w _ => w.truthy = true) := by
  have := equal_spec
  have := last_spec
  have := int_eq
  simp only [post, postProgram, body, List.drop]
  derive_triple using HeapWorld.setLocal
  rintro m ⟨⟨hready, ha, hx, hr, -⟩, ns, n, rfl, rfl, hA⟩
  refine ⟨(_, m.frames), ⟨hr, by rw [ha], hA, rfl⟩, ?_⟩
  rintro w m' hs ⟨rfl, hA', hf⟩
  have hready' : FrameReady m' := frameReady_of_frames hf hs hready
  simp only [Branches, getLocal_setLocal_self hready', truthy_bool]
  refine ⟨fun _ => ⟨(_, (m'.setLocal "__dt_t1" (.bool true)).frames), ⟨?_, rfl, hA', rfl⟩, ?_⟩,
    fun h => absurd h (by decide)⟩
  · rw [getLocal_setLocal_ne _ _ (by decide), getLocal_of_frames hf hs, ha]
  · rintro w m'' hs' ⟨rfl, -, hf'⟩
    refine ⟨n, n, by simp, ?_, by simp [eqV, truthy_bool]⟩
    rw [getLocal_of_frames hf' hs', getLocal_setLocal_ne _ _ (by decide),
      getLocal_of_frames hf hs, hx]

/-! ## The contract -/

/-- **`Lists.add` meets its contract**, proved through the logic. -/
theorem contract_holds : Statement := by
  intro xs x rest
  refine holdsAt_of_triples (HeapWorld.frameFree _) (rootClean_world xs rest)
    (HeapWorld.world _ _ _) (ArrAt xs) (fun _ _ _ h => h) (ArrAtIn.world _ xs rest) True
    (Result x)
    (fun _ _ _ _ h => h) (by decide) (by decide) (by simp only [List.length]; decide)
    (fun _ => (pre_derivable _ _).sound) (fun ht _ => ?_) ?_
    (fun v => (post_derivable x v).sound)
  · obtain ⟨harr, hx, -⟩ := ht
    obtain ⟨ns, rfl⟩ := den_int_array _ xs rest harr
    obtain ⟨n, rfl⟩ : ∃ n, x = .int n := by cases x <;> simp_all [denM, isIntV]
    exact (call_derivable ns n).sound
  · rintro m v ⟨ns, n, -, rfl, hA⟩
    exact den_of_ints (ns ++ [n]) (arrElems_slot hA)

/-- info: 'Books.ProgramLogic.Examples.ListsAdd.contract_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contract_holds

end Books.ProgramLogic.Examples.ListsAdd
