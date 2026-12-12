import Books.ProgramLogic.World
import Books.ProgramLogic.Method

/-!
# Worlds given by a heap

`HeapWorld H₀` is the world of the machines whose heap is `H₀`'s objects, then any
objects at all (`grownHeap`, the same shape as `Books.Contracts.grow`). Writing the
heap as `H₀`'s objects `++ extra` lets the kernel read `H₀`'s classes and method
tables with `extra` unknown, so a fact such as `IntBinop` is one evaluation of
`invoke` (`IntBinop.of_grownHeap`).

Binding a local keeps the world, and so does allocating an object. It reads only
the heap, so pushing or popping a frame keeps it too (`HeapWorld.frameFree`).
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

/-- `H₀`'s objects, then `extra`. -/
def grownHeap (H₀ : Heap) (extra : List RubyCore.Object) : Heap :=
  { H₀ with objs := ⟨H₀.objs.toList ++ extra⟩ }

/-- The machines whose heap extends `H₀`. -/
def HeapWorld (H₀ : Heap) : Assn := fun m => ∃ extra, m.heap = grownHeap H₀ extra

theorem HeapWorld.setLocal {H₀ : Heap} {m : Machine} (h : HeapWorld H₀ m) (x : String)
    (v : Value) : HeapWorld H₀ (m.setLocal x v) :=
  h

theorem grownHeap_alloc (H₀ : Heap) (extra : List RubyCore.Object) (o : RubyCore.Object) :
    ((grownHeap H₀ extra).alloc o).2 = grownHeap H₀ (extra ++ [o]) := by
  simp [grownHeap, Heap.alloc]

theorem HeapWorld.allocStr {H₀ : Heap} {m : Machine} (h : HeapWorld H₀ m) (s : String) :
    HeapWorld H₀ (Builtins.allocStr m s).2 := by
  obtain ⟨extra, he⟩ := h
  exact ⟨_, by simp only [Builtins.allocStr, he]; exact grownHeap_alloc _ _ _⟩

theorem eq_withHeap {m : Machine} {H : Heap} (h : m.heap = H) : m = { m with heap := H } := by
  cases m; cases h; rfl

/-- An `IntBinop` fact for a heap world, from `invoke` on the grown heap. -/
theorem IntBinop.of_grownHeap {H₀ : Heap} {op : String} {f : Int → Int → Value}
    (h : ∀ (m : Machine) (site : SendSite) (x y : Int) (extra : List RubyCore.Object),
      Interp.invoke { m with heap := grownHeap H₀ extra } (.int x) site op [.int y] none [] =
        .next { m with heap := grownHeap H₀ extra, ctl := .value (f x y) }) :
    IntBinop (HeapWorld H₀) op f := by
  intro m site x y ⟨extra, he⟩
  rw [eq_withHeap (m := m) he]
  exact h m site x y extra

theorem HeapWorld.frameFree (H₀ : Heap) : FrameFree (HeapWorld H₀) :=
  fun _ _ _ h => h

/-- A `TopConst` fact for a heap world, from `Object`'s constants in `H₀`. -/
theorem TopConst.of_grownHeap {H₀ : Heap} {n : String} {v : Value}
    (h : ∀ extra : List RubyCore.Object, constOwn (grownHeap H₀ extra) Boot.objectId n = some v) :
    TopConst (HeapWorld H₀) n v := by
  intro m ⟨extra, he⟩
  rw [show (idle m).heap = m.heap from rfl] at he
  rw [he]; exact h extra

end Books.ProgramLogic
