import Books.Contracts.Proved.ListsAdd
import Books.ProgramLogic.Worlds.ArrayArg
import Books.ProgramLogic.IntOps

/-!
# The world of `Lists.add`'s contract

The contract's world (`Books/Contracts/Proved/ListsAdd.lean`) is the program's
machine `m₀`, after its definitions, then the array argument, then any objects. Its
world invariant here is `HeapWorld m₀.heap`: the heap is `m₀`'s objects and then
any others. What the proof needs of it:

* the constant `Lists` (`lists_const`), and that calling `Lists.add` enters its body
  (`add_entry`);
* the builtins the programs call on the array argument, `push`, `equal?` and `last`,
  with specifications from `Worlds/ArrayArg.lean`; and Integer `==`.

Each is one kernel evaluation of the dispatch with the rest of the machine unknown
(`world_dispatch`). The array argument is the first object after `m₀`'s (`ArrAt`).
-/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Books.ProgramLogic.Examples.ListsAdd
open RubyCore Books Books.ProgramLogic Books.Contracts.Denotation
open Books.Contracts.Proved.ListsAdd (m₀)

/-- The world: `m₀`'s objects, then any. -/
abbrev W : Assn := HeapWorld m₀.heap

/-- The array argument: the first object after `m₀`'s. -/
abbrev arr : Value := slot m₀ 0

/-- The array argument holds `xs`. -/
abbrev ArrAt (xs : Array Value) : Assn := ArrAtIn m₀.heap xs

/-! ## The program's own definitions -/

/-- The module `Lists`. -/
def listsV : Value := (constOwn m₀.heap Boot.objectId "Lists").getD .nil

/-- `Lists.add`'s body: `arr.push(x)`. -/
def addBody : Expr := .send (some (.var .lvar "arr")) "push" [.var .lvar "x"] none

/-- `Lists.add`, as the definitions left it. -/
def addDef : MethodDef := ((lookup m₀.heap listsV "add").map (·.2)).getD default

/-! ## The dispatches, evaluated by the kernel

Every fact the proof takes from the world is one evaluation of the dispatch, with
the rest of the machine, the call site and the unknown objects left as variables.
They are one declaration because the kernel then builds `m₀`, which means running
the program's definitions, once rather than once per fact. -/

theorem world_dispatch :
    Checker.Soundness.rootCleanB m₀ = true ∧
    (∀ extra : List RubyCore.Object,
      constOwn (grownHeap m₀.heap extra) Boot.objectId "Lists" = some listsV) ∧
    (∀ (m : Machine) (site : SendSite) (a b : Value) (extra : List RubyCore.Object),
      Interp.invoke { m with heap := grownHeap m₀.heap extra } listsV site "add" [a, b] none [] =
        .next (enter { m with heap := grownHeap m₀.heap extra }
          (methodFrame listsV "add" addDef ["arr", "x"] [a, b]) addBody)) ∧
    (∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)
        (rest : List RubyCore.Object) (n : Int),
      Interp.invoke (withArr m₀.heap m xs k rest) arr site "push" [.int n] none [] =
        .next { withArr m₀.heap m (xs ++ #[.int n]) (k + 1) rest with ctl := .value arr }) ∧
    (∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)
        (rest : List RubyCore.Object),
      Interp.invoke (withArr m₀.heap m xs k rest) arr site "last" [] none [] =
        .next { withArr m₀.heap m xs k rest with ctl := .value (xs.back?.getD .nil) }) ∧
    (∀ (m : Machine) (site : SendSite) (xs : Array Value) (k : Nat)
        (rest : List RubyCore.Object),
      Interp.invoke (withArr m₀.heap m xs k rest) arr site "equal?" [arr] none [] =
        .next { withArr m₀.heap m xs k rest with ctl := .value (.bool true) }) ∧
    (∀ (m : Machine) (site : SendSite) (x y : Int) (extra : List RubyCore.Object),
      Interp.invoke { m with heap := grownHeap m₀.heap extra } (.int x) site "==" [.int y] none [] =
        .next { m with heap := grownHeap m₀.heap extra, ctl := .value (.bool (x == y)) }) := by
  refine ⟨?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · kernel_rfl
  · kernel_rfl
  all_goals intro m site; cases site <;> intros <;> kernel_rfl

/-! ## What the proof uses -/

theorem lists_const : TopConst W "Lists" listsV := TopConst.of_grownHeap world_dispatch.2.1

theorem add_entry : MethodEntry W listsV "add" ["arr", "x"] addBody := by
  refine MethodEntry.of_frame addDef fun m site args ⟨extra, he⟩ hlen => ?_
  match args, hlen with
  | [a, b], _ =>
    rw [eq_withHeap (m := m) he]
    exact world_dispatch.2.2.1 m site a b extra

/-- `m₀` has no enumerator running, nor does any world machine. -/
theorem rootClean_world (xs : Array Value) (rest : List RubyCore.Object) :
    Checker.Soundness.RootClean (world m₀ [xs] rest) :=
  RootClean.world (Checker.Soundness.rootCleanB_sound world_dispatch.1) [xs] rest

/-- `arr.push(n)`: the array gains `n`. -/
theorem push_spec : Spec W "push" (Array Value × Int)
    (fun g r args m => r = arr ∧ args = [.int g.2] ∧ ArrAt g.1 m)
    (fun g _ _ v m => v = arr ∧ ArrAt (g.1 ++ #[.int g.2]) m) :=
  push_spec_of world_dispatch.2.2.2.1

/-- `arr.last`: the last element. -/
theorem last_spec : Spec W "last" (Array Value × Array Frame)
    (fun g r args m => r = arr ∧ args = [] ∧ ArrAt g.1 m ∧ m.frames = g.2)
    (fun g _ _ v m => v = g.1.back?.getD .nil ∧ ArrAt g.1 m ∧ m.frames = g.2) :=
  reader_spec_of world_dispatch.2.2.2.2.1

/-- `arr.equal?(arr)` is `true`. -/
theorem equal_spec : Spec W "equal?" (Array Value × Array Frame)
    (fun g r args m => r = arr ∧ args = [arr] ∧ ArrAt g.1 m ∧ m.frames = g.2)
    (fun g _ _ v m => v = .bool true ∧ ArrAt g.1 m ∧ m.frames = g.2) :=
  self_arg_spec_of world_dispatch.2.2.2.2.2.1

/-- Integer `==` is the builtin. -/
theorem int_eq : IntBinop W "==" eqV :=
  IntBinop.congr (fun x y => by rw [eqV, int_beq]) (f := fun x y => .bool (x == y))
    (IntBinop.of_grownHeap world_dispatch.2.2.2.2.2.2)

/-- info: 'Books.ProgramLogic.Examples.ListsAdd.add_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_entry

end Books.ProgramLogic.Examples.ListsAdd
