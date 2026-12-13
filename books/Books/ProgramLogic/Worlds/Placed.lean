import Books.ProgramLogic.Worlds.ObjectArg
import Books.Contracts.Placement
import Books.Lib.Exec

/-!
# Object arguments at any ids

A contract's object arguments can be anywhere after the program's machine `m₀`
(`Books/Contracts/Placement.lean`). A proof that holds wherever they are takes as
its world the machines whose heap extends `m₀`'s and holds each argument's object
at its id: `PlacedWorld m₀.heap ps`, with `ps` the (id, object) pairs. The ids are
variables; nothing here computes one.

Calling a method on an argument reads the receiver only through `heap.get o`: its
payload and its class. `invoke_ref_dispatch` and `classOf_of_class` turn those
reads into the class `k` of the argument's object, after which the dispatch no
longer reads `o`, and the kernel evaluates the rest with `o` a variable
(`ref_dispatch`). So one dispatch fact per class and method serves every argument
of that class, at every id. A field read (`ivarOf_placed`) is likewise the object's
own field. Both hold at the first free ids too, which is one placement among the
rest, so a proof in this world proves a contract's strong statement and its
concrete one alike.

The objects are fixed, as in `ObjectArg.lean`: a program that wrote a field would
leave the world, and the prover states a contract this way only when nothing
writes one after `initialize`.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Books.Contracts.Denotation Checker.Soundness

/-- The machines whose heap extends `H₀` and holds each `(id, object)` of `ps`. -/
def PlacedWorld (H₀ : Heap) (ps : List (ObjId × RubyCore.Object)) : Assn := fun m =>
  HeapWorld H₀ m ∧ ∀ p ∈ ps, m.heap.get p.1 = p.2

theorem PlacedWorld.frameFree (H₀ : Heap) (ps : List (ObjId × RubyCore.Object)) :
    FrameFree (PlacedWorld H₀ ps) :=
  fun _ _ _ h => h

/-- A machine of the world with the arguments is one of the world without them, so
    the facts about the program's own constants and methods carry over (`.mono`). -/
theorem PlacedWorld.sub {H₀ : Heap} {ps : List (ObjId × RubyCore.Object)} :
    ∀ m, PlacedWorld H₀ ps m → HeapWorld H₀ m :=
  fun _ h => h.1

/-- A placement's machine is one of the world with its arguments. -/
theorem PlacedWorld.of_placement {m₀ : Machine} {objs : List RubyCore.Object}
    (P : Placement m₀ objs) : PlacedWorld m₀.heap (P.ids.zip objs) (idle P.machine) :=
  ⟨⟨P.extra, rfl⟩, P.holds⟩

/-- No enumerator runs in a placement's machine if none runs in `m₀`. -/
theorem RootClean.grow {m₀ : Machine} (h : RootClean m₀) (extra : List RubyCore.Object) :
    RootClean (grow m₀ extra) :=
  h

/-! ## Calling a method on an argument -/

/-- An ordinary object of class `k`: no payload and no singleton class. -/
def OfClass (h : Heap) (o k : ObjId) : Prop :=
  (h.get o).payload = .none ∧ (h.get o).eigen = none ∧ (h.get o).klass = k

theorem classOf_of_class {h : Heap} {o k : ObjId} (hc : OfClass h o k) :
    classOf h (.ref o) = k := by
  simp [classOf, hc.2.1, hc.2.2]

/-- **Calling a method on an ordinary object is dispatch**, not one of the special
    cases (`send`, a Hash's default proc, a class's own builtins). -/
theorem invoke_ref_dispatch (m : Machine) (o : ObjId) (site : SendSite) (meth : String)
    (args : List Value)
    (hsend : (meth == "send" || meth == "public_send" || meth == "__send__") = false)
    (hp : (m.heap.get o).payload = .none) :
    Interp.invoke m (.ref o) site meth args none [] =
      Interp.invoke.invokeDispatch m (.ref o) site meth args none [] := by
  rw [Interp.invoke.eq_def]
  simp only [hsend, Bool.false_and, Bool.false_eq_true, if_false, hp]

/-- A dispatch fact for a method of class `k` on an ordinary object of it at the id
    `o`, for any `o`: the receiver's reads become `k`, and the kernel does the rest. -/
macro "ref_dispatch" : tactic => `(tactic| (
  intro m site extra o hc
  rw [invoke_ref_dispatch _ _ _ _ _ rfl hc.1]
  unfold Interp.invoke.invokeDispatch
  simp only [lookup, classOf_of_class hc]
  cases site <;> (show _ = _; kernel_rfl)))

/-- An argument whose object is an ordinary instance of `k` is one in every machine
    of the world. -/
theorem OfClass.of_mem {H₀ : Heap} {ps : List (ObjId × RubyCore.Object)} {m : Machine}
    (hw : PlacedWorld H₀ ps m) {o k : ObjId} {obj : RubyCore.Object} (hm : (o, obj) ∈ ps)
    (hp : obj.payload = .none) (he : obj.eigen = none) (hk : obj.klass = k) :
    OfClass m.heap o k := by
  have hg : m.heap.get o = obj := hw.2 _ hm
  exact ⟨hg ▸ hp, hg ▸ he, hg ▸ hk⟩

/-- **Calling a method of `k` on an argument enters its body**, from one dispatch
    fact for the class, for a method without parameters (a field reader). -/
theorem MethodEntry.of_class {H₀ : Heap} {ps : List (ObjId × RubyCore.Object)} {o k : ObjId}
    {meth : String} {body : Expr} (md : MethodDef)
    (hd : ∀ (m : Machine) (site : SendSite) (extra : List RubyCore.Object) (o : ObjId),
      OfClass (grownHeap H₀ extra) o k →
      Interp.invoke { m with heap := grownHeap H₀ extra } (.ref o) site meth [] none [] =
        .next (enter { m with heap := grownHeap H₀ extra }
          (methodFrame (.ref o) meth md [] []) body))
    (hc : ∀ m, PlacedWorld H₀ ps m → OfClass m.heap o k) :
    MethodEntry (PlacedWorld H₀ ps) (.ref o) meth [] body :=
  MethodEntry.of_frame md fun m site args hw hlen => by
    have hcls := hc _ hw
    obtain ⟨⟨extra, he⟩, -⟩ := hw
    match args, hlen with
    | [], _ =>
      rw [show (idle m).heap = m.heap from rfl] at he hcls
      rw [eq_withHeap (m := m) he] at hcls ⊢
      exact hd m site extra o hcls

/-- An argument's field, in every machine of the world: its object's. -/
theorem ivarOf_placed {H₀ : Heap} {ps : List (ObjId × RubyCore.Object)} {m : Machine}
    (hw : PlacedWorld H₀ ps m) {o : ObjId} {obj : RubyCore.Object} (hm : (o, obj) ∈ ps)
    (x : String) : ivarOf m.heap (.ref o) x = ((obj.ivars.find? (·.1 == x)).map (·.2)).getD .nil := by
  simp only [ivarOf, hw.2 _ hm]
  cases obj.ivars.find? (·.1 == x) <;> rfl

/-- The `i`-th argument's field, in every machine of a placement's world. -/
theorem _root_.Books.Contracts.Denotation.Placement.ivarOf_arg {m₀ : Machine} {objs : List RubyCore.Object} (P : Placement m₀ objs)
    {m : Machine} (hw : PlacedWorld m₀.heap (P.ids.zip objs) m) {i : Nat} (hi : i < objs.length)
    (x : String) :
    ivarOf m.heap (P.arg i) x = (((objs.getD i default).ivars.find? (·.1 == x)).map (·.2)).getD .nil :=
  ivarOf_placed hw (P.mem_zip hi) x

/-- The `i`-th argument is an ordinary instance of `k`, in every machine of a
    placement's world, if its object is. -/
theorem _root_.Books.Contracts.Denotation.Placement.ofClass_arg {m₀ : Machine} {objs : List RubyCore.Object} (P : Placement m₀ objs)
    {m : Machine} (hw : PlacedWorld m₀.heap (P.ids.zip objs) m) {i : Nat} (hi : i < objs.length)
    {k : ObjId} (hp : (objs.getD i default).payload = .none)
    (he : (objs.getD i default).eigen = none) (hk : (objs.getD i default).klass = k) :
    OfClass m.heap (P.ids.getD i 0) k :=
  OfClass.of_mem hw (P.mem_zip hi) hp he hk

/-! ## Field readers on several arguments -/

/-- **A field reader on any of several objects**, from one specification per
    `(receiver, field value)` entry of `t`. The ghost is the caller's locals and the
    value; the precondition is that the receiver and the value are an entry. A
    verification condition picks the entry by unification (`mem_pick`), so two
    arguments need not be told apart by reasoning about their ids. -/
theorem entries_reader_spec {W : Assn} {meth : String} (t : List (Value × Value))
    (h : ∀ r v, (r, v) ∈ t → Spec W meth (List (String × Value))
      (fun L s args m => s = r ∧ args = [] ∧ LocalsAt L m) (fun L _ _ w m => w = v ∧ LocalsAt L m)) :
    Spec W meth (List (String × Value) × Value)
      (fun g s args m => (s, g.2) ∈ t ∧ args = [] ∧ LocalsAt g.1 m)
      (fun g _ _ w m => w = g.2 ∧ LocalsAt g.1 m) := by
  rintro ⟨L, v⟩ m site r args hk hc hw ⟨hmem, hargs, hL⟩
  exact h r v hmem L m site r args hk hc hw ⟨rfl, hargs, hL⟩

/-! ## Arguments told apart by their ids

Two arguments are two objects (`Placement.distinct`). A reader's table is keyed by
the arguments' values, and these decide which entry a receiver is. -/

@[simp] theorem fieldAt_self {k v : Value} {t : List (Value × Value)} :
    fieldAt ((k, v) :: t) k = v := by
  simp [fieldAt]

theorem fieldAt_ref_ne {a b : ObjId} {v : Value} {t : List (Value × Value)} (h : a ≠ b) :
    fieldAt ((.ref a, v) :: t) (.ref b) = fieldAt t (.ref b) := by
  simp [fieldAt, Ne.symm h]

end Books.ProgramLogic
