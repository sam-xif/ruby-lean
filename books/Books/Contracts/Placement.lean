import Books.Contracts.Denotation

/-!
# Where a contract's object arguments are

A typed contract quantifies over the machines of its world: the program's machine
`m₀`, then more objects. The object arguments (an array, an instance) are among
those objects. Where exactly is a choice, and this file makes it a parameter.

* A **`Placement m₀ objs`** puts the argument objects `objs` at ids `ids` in the
  machine `grow m₀ extra`: each id is fresh (not one of `m₀`'s objects), the ids
  are distinct, and each holds its object. Nothing else is said about the ids.
* A **family of placements** is a type `F` with a map `Placements.place` to
  placements. A contract's statement is stated once, for any family
  (`Statement F` in a contract's file), and is about `HoldsAt` at each placement
  of the family.
* Two families are instances. **`Placement` itself**, every placement: the
  strong statement, true when the contract does not depend on where its
  arguments are. **`FirstFree`**, the arguments at the first free ids in
  argument order, then any objects (`rest`): the concrete statement, the same as
  `HoldsAt (world m₀ objs rest) [slot m₀ 0, …]`, definitionally.

The strong statement implies the statement for every family, the concrete one
included, since every family's placements are placements (`place`).

The two come apart because the model can observe an id. Reading an object at an
id, or testing two ids for equality, is decided by the placement's facts, but
`Object#inspect` writes the id into a String (`fakeAddr`). A contract that depends
on that text holds at the first free ids and not everywhere. A proof through the
program logic, which never computes an id, proves the strong statement; a proof
that runs the programs in the kernel needs concrete ids, and proves the concrete
one.
-/

namespace Books.Contracts.Denotation

open RubyCore

set_option autoImplicit false

/-- **A placement of the argument objects `objs`**: the objects after `m₀`'s
(`extra`), and the id of each argument's object among them. -/
structure Placement (m₀ : Machine) (objs : List RubyCore.Object) where
  /-- The objects after `m₀`'s. -/
  extra : List RubyCore.Object
  /-- The id of each argument's object, in argument order. -/
  ids : List ObjId
  length_ids : ids.length = objs.length
  /-- No argument is one of `m₀`'s objects. -/
  fresh : ∀ a ∈ ids, m₀.heap.objs.size ≤ a
  /-- Each argument's object is in the heap. -/
  bound : ∀ a ∈ ids, a < m₀.heap.objs.size + extra.length
  /-- Two arguments are two objects. -/
  distinct : ids.Nodup
  /-- Each argument's id holds its object. -/
  holds : ∀ p ∈ ids.zip objs, (grow m₀ extra).heap.get p.1 = p.2

/-- The machine a placement gives. -/
def Placement.machine {m₀ : Machine} {objs : List RubyCore.Object} (P : Placement m₀ objs) :
    Machine :=
  grow m₀ P.extra

/-- The `i`-th object argument, as a value. -/
def Placement.arg {m₀ : Machine} {objs : List RubyCore.Object} (P : Placement m₀ objs)
    (i : Nat) : Value :=
  .ref (P.ids.getD i 0)

/-- **The first free ids**: the `i`-th argument at the `i`-th id after `m₀`'s, then
any objects. -/
structure FirstFree (m₀ : Machine) (objs : List RubyCore.Object) where
  /-- The objects after the arguments. -/
  rest : List RubyCore.Object

/-- The ids after `m₀`'s, `n` of them. -/
def firstIds (m₀ : Machine) (n : Nat) : List ObjId :=
  (List.range n).map (m₀.heap.objs.size + ·)

theorem firstIds_nodup (m₀ : Machine) (n : Nat) : (firstIds m₀ n).Nodup :=
  List.Pairwise.map _ (fun _ _ h e => h (Nat.add_left_cancel e)) List.nodup_range

theorem mem_firstIds {m₀ : Machine} {n a : Nat} :
    a ∈ firstIds m₀ n ↔ ∃ i, i < n ∧ m₀.heap.objs.size + i = a := by
  simp [firstIds]

theorem firstIds_holds (m₀ : Machine) (objs rest : List RubyCore.Object) :
    ∀ p ∈ (firstIds m₀ objs.length).zip objs, (grow m₀ (objs ++ rest)).heap.get p.1 = p.2 := by
  intro p hp
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hp
  have hi' : i < objs.length := by simp at hi; omega
  have hp1 : p.1 = m₀.heap.objs.size + i := by
    rw [← hpi]; simp [firstIds]
  have hp2 : p.2 = objs[i] := by
    rw [← hpi]; simp
  rw [hp1, hp2, grow_get_right, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
  rfl

/-- The placement at the first free ids. -/
def FirstFree.placement {m₀ : Machine} {objs : List RubyCore.Object} (f : FirstFree m₀ objs) :
    Placement m₀ objs where
  extra := objs ++ f.rest
  ids := firstIds m₀ objs.length
  length_ids := by simp [firstIds]
  fresh a ha := by obtain ⟨i, -, rfl⟩ := mem_firstIds.1 ha; omega
  bound a ha := by obtain ⟨i, hi, rfl⟩ := mem_firstIds.1 ha; simp; omega
  distinct := firstIds_nodup m₀ objs.length
  holds := firstIds_holds m₀ objs f.rest

/-- **A family of placements**: a type of descriptions, each giving a placement. -/
class Placements (F : Machine → List RubyCore.Object → Type) where
  place {m₀ : Machine} {objs : List RubyCore.Object} : F m₀ objs → Placement m₀ objs

/-- Every placement. -/
instance : Placements Placement := ⟨id⟩

/-- The first free ids. -/
instance : Placements FirstFree := ⟨FirstFree.placement⟩

/-- The machine of the placement `f` describes. -/
abbrev Placements.machine {F : Machine → List RubyCore.Object → Type} [Placements F]
    {m₀ : Machine} {objs : List RubyCore.Object} (f : F m₀ objs) : Machine :=
  (Placements.place f).machine

/-- The `i`-th object argument of the placement `f` describes. -/
abbrev Placements.arg {F : Machine → List RubyCore.Object → Type} [Placements F]
    {m₀ : Machine} {objs : List RubyCore.Object} (f : F m₀ objs) (i : Nat) : Value :=
  (Placements.place f).arg i

@[simp] theorem Placements.machine_placement {m₀ : Machine} {objs : List RubyCore.Object}
    (P : Placement m₀ objs) : Placements.machine P = P.machine :=
  rfl

@[simp] theorem Placements.arg_placement {m₀ : Machine} {objs : List RubyCore.Object}
    (P : Placement m₀ objs) (i : Nat) : Placements.arg P i = P.arg i :=
  rfl

/-- The `i`-th argument's id holds the `i`-th object. -/
theorem Placement.mem_zip {m₀ : Machine} {objs : List RubyCore.Object} (P : Placement m₀ objs)
    {i : Nat} (hi : i < objs.length) : (P.ids.getD i 0, objs.getD i default) ∈ P.ids.zip objs := by
  have hi' : i < P.ids.length := P.length_ids ▸ hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
    Option.getD_some]
  exact List.mem_iff_getElem.2 ⟨i, by simp [P.length_ids, hi], by simp⟩

/-- At the first free ids, the machine is the world with the arguments first. -/
theorem FirstFree.machine (m₀ : Machine) (objs : List RubyCore.Object) (f : FirstFree m₀ objs) :
    (Placements.place f).machine = world m₀ objs f.rest :=
  rfl

/-- At the first free ids, the `i`-th argument is the `i`-th `slot`. -/
theorem FirstFree.arg (m₀ : Machine) (objs : List RubyCore.Object) (f : FirstFree m₀ objs)
    (i : Nat) (hi : i < objs.length) : (Placements.place f).arg i = slot m₀ i := by
  simp [Placements.place, FirstFree.placement, Placement.arg, firstIds, slot, hi]

end Books.Contracts.Denotation
