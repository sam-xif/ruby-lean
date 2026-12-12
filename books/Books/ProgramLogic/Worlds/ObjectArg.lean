import Books.ProgramLogic.Worlds.HeapWorld
import Books.ProgramLogic.Rules.Ivar
import Books.Contracts.Denotation

/-!
# Object arguments after a known heap

A typed contract's object arguments (`Books/Contracts/Denotation.lean`) are new
objects placed after the program's machine `m₀`: ordinary instances of their class,
whose instance variables hold the statement's values. A proof about them takes as
its world the machines whose heap is `m₀`'s objects, then those objects, then any:
`HeapWorld (grownHeap m₀.heap objs)`. Every lemma about heap worlds applies to it,
and a fact proved for the larger `HeapWorld m₀.heap` holds in it too (the `.mono`
lemmas), so the facts about the program's own constants and methods are proved
once, without the objects.

What is new is calling a method on an object argument. `MethodEntry.of_objects`
gives it from one dispatch fact, evaluated in the kernel with the objects' field
values unknown, and `ivarOf_grown` reads a field of one.

The objects are fixed: a machine of this world has each argument at its own place,
holding the same fields. A program that wrote a field would leave the world, and
the prover states a contract this way only when nothing writes one after
`initialize` (`Books/Contracts/prover/types.py`).
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Books.Contracts.Denotation Checker.Soundness

theorem grownHeap_grownHeap (H : Heap) (a b : List RubyCore.Object) :
    grownHeap (grownHeap H a) b = grownHeap H (a ++ b) := by
  simp [grownHeap]

/-- A machine of the world with the objects is one of the world without them. -/
theorem HeapWorld.of_grown {H : Heap} {objs : List RubyCore.Object} {m : Machine}
    (h : HeapWorld (grownHeap H objs) m) : HeapWorld H m := by
  obtain ⟨extra, he⟩ := h
  exact ⟨objs ++ extra, by rw [he, grownHeap_grownHeap]⟩

theorem TopConst.mono {W W' : Assn} {n : String} {v : Value} (hw : ∀ m, W' m → W m)
    (h : TopConst W n v) : TopConst W' n v :=
  fun m hm => h m (hw _ hm)

theorem IntBinop.mono {W W' : Assn} {op : String} {f : Int → Int → Value}
    (hw : ∀ m, W' m → W m) (h : IntBinop W op f) : IntBinop W' op f :=
  fun m site x y hm => h m site x y (hw _ hm)

theorem MethodEntry.mono {W W' : Assn} {r : Value} {meth : String} {ps : List String}
    {body : Expr} (hw : ∀ m, W' m → W m) (h : MethodEntry W r meth ps body) :
    MethodEntry W' r meth ps body :=
  fun m site args hm hlen => h m site args (hw _ hm) hlen

/-- The world with the objects is a world of the objects' contract. -/
theorem HeapWorld.objects (m₀ : Machine) (objs rest : List RubyCore.Object) :
    HeapWorld (grownHeap m₀.heap objs) (idle (world m₀ [] (objs ++ rest))) :=
  ⟨rest, by simp [idle, world, grow, grownHeap]⟩

/-- The `j`-th object after `H`'s, in a machine of the world with the objects. -/
theorem get_grown {H : Heap} {objs : List RubyCore.Object} {m : Machine}
    (h : HeapWorld (grownHeap H objs) m) {j : Nat} (hj : j < objs.length) :
    m.heap.get (H.objs.size + j) = objs[j] := by
  obtain ⟨extra, he⟩ := h
  rw [he, grownHeap_grownHeap]
  simp [grownHeap, Heap.get, Array.getD_eq_getD_getElem?, List.getElem?_append_right,
    List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- A field of the `j`-th object argument. -/
theorem ivarOf_grown {H : Heap} {objs : List RubyCore.Object} {m : Machine}
    (h : HeapWorld (grownHeap H objs) m) {j : Nat} (hj : j < objs.length) (x : String) :
    ivarOf m.heap (.ref (H.objs.size + j)) x =
      ((objs[j].ivars.find? (·.1 == x)).map (·.2)).getD .nil := by
  simp only [ivarOf, get_grown h hj]
  cases objs[j].ivars.find? (·.1 == x) <;> rfl

/-- Calling a method on an object argument enters its body, from the dispatch in a
    machine whose heap is `H`'s objects, the arguments, then any. -/
theorem MethodEntry.of_objects {H : Heap} {objs : List RubyCore.Object} {r : Value}
    {meth : String} {ps : List String} {body : Expr} (md : MethodDef)
    (h : ∀ (m : Machine) (site : SendSite) (args : List Value) (extra : List RubyCore.Object),
      args.length = ps.length →
      Interp.invoke { m with heap := grownHeap H (objs ++ extra) } r site meth args none [] =
        .next (enter { m with heap := grownHeap H (objs ++ extra) }
          (methodFrame r meth md ps args) body)) :
    MethodEntry (HeapWorld (grownHeap H objs)) r meth ps body :=
  MethodEntry.of_frame md fun m site args ⟨extra, he⟩ hlen => by
    rw [show (idle m).heap = m.heap from rfl, grownHeap_grownHeap] at he
    rw [eq_withHeap (m := m) he]
    exact h m site args extra hlen

/-- After a call that pushed frames above the caller's and restored the stack, the
    caller's frame is the same. -/
theorem frameOf_append {m m' : Machine} (h : FrameReady m) (hs : m'.stack = m.stack)
    (fs : Array Frame) (hf : m'.frames = m.frames ++ fs) : frameOf m' = frameOf m := by
  have hne := h.1
  simp only [frameOf, hs, hf, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hne]

theorem LocalsAt.append {m m' : Machine} {L : List (String × Value)} (h : LocalsAt L m)
    (hs : m'.stack = m.stack) (fs : Array Frame) (hf : m'.frames = m.frames ++ fs) :
    LocalsAt L m' := by
  have hfr := frameOf_append h.1 hs fs hf
  refine ⟨⟨by rw [hs, hf, Array.size_append]; exact Nat.lt_of_lt_of_le h.1.1 (by omega), ?_⟩, ?_⟩
  · show (frameOf m').localAlias = none; rw [hfr]; exact h.1.2
  · rw [hfr]; exact h.2

/-- A local the caller's frame binds. -/
theorem LocalsAt.getLocal {m : Machine} {L : List (String × Value)} (h : LocalsAt L m)
    {x : String} {v : Value} (hx : L.find? (·.1 == x) = some (x, v)) : m.getLocal x = v := by
  obtain ⟨hr, pre, rest, hl, hpre⟩ := h
  have hmem : (x, v) ∈ L := List.mem_of_find?_eq_some hx
  have hnone : pre.find? (·.1 == x) = none :=
    List.find?_eq_none.2 fun p hp => by simpa using hpre p hp (x, v) hmem
  exact getLocal_of_find hr (y := x) (by rw [hl, List.find?_append, List.find?_append, hnone, hx]; rfl)

/-- **Binding a name outside `L` keeps `LocalsAt L`**: in the current frame the new
    binding goes in front, and in an enclosing one the current frame is unchanged. -/
theorem LocalsAt.setLocal {m : Machine} {L : List (String × Value)} (h : LocalsAt L m)
    (x : String) (v : Value) (hx : x ∉ L.map (·.1)) : LocalsAt L (m.setLocal x v) := by
  obtain ⟨hr, pre, rest, hl, hpre⟩ := h
  refine ⟨hr.setLocal x v, ?_⟩
  rw [Checker.Soundness.setLocal_eq_setAt]
  generalize Machine.setLocal.owner m x _ _ _ = T
  by_cases hT : T = m.stack.headD 0
  · subst hT
    have hf : frameOf (Checker.Soundness.setAt m x v (m.stack.headD 0)) =
        Checker.Soundness.setFrame m x v (m.stack.headD 0) := by
      simp only [frameOf, Checker.Soundness.setAt]
      exact Checker.Soundness.framesD_set!_self _ _ _ hr.1
    have hL : L.filter (·.1 != x) = L := List.filter_eq_self.2 fun q hq => by
      have : q.1 ≠ x := fun e => hx (List.mem_map.2 ⟨q, hq, e⟩)
      simpa using this
    refine ⟨(x, v) :: pre.filter (·.1 != x), rest.filter (·.1 != x), ?_, ?_⟩
    · rw [hf]
      show (x, v) :: (frameOf m).locals.filter (·.1 != x) = _
      rw [hl, List.filter_append, List.filter_append, hL]; rfl
    · intro p hp q hq
      rcases List.mem_cons.1 hp with rfl | hp
      · exact fun e => hx (List.mem_map.2 ⟨q, hq, e.symm⟩)
      · exact hpre p (List.mem_filter.1 hp).1 q hq
  · have hf : frameOf (Checker.Soundness.setAt m x v T) = frameOf m := by
      simp only [frameOf, Checker.Soundness.setAt]
      exact Checker.Soundness.framesD_set!_ne _ _ _ _ (Ne.symm hT)
    exact ⟨pre, rest, hf ▸ hl, hpre⟩

theorem LocalsAt.frameReady {m : Machine} {L : List (String × Value)} (h : LocalsAt L m) :
    FrameReady m := h.1

/-- The temporary just bound reads back. -/
theorem LocalsAt.getLocal_setLocal_self {m : Machine} {L : List (String × Value)}
    (h : LocalsAt L m) (x : String) (v : Value) : (m.setLocal x v).getLocal x = v :=
  Books.ProgramLogic.getLocal_setLocal_self h.1 x v

/-- **A method of the program that reads an instance variable** (`def x = @x`):
    called on `r`, it answers `r`'s field `f`, which is `v` in every machine of the
    world, and leaves the caller's frame as it was, under the one it pushed. The ghost is the caller's locals (`LocalsAt`),
    which a caller reads again after the call; a specification from `spec_of_body`
    cannot say so, since its postcondition may not read the frames. -/
theorem field_reader_spec {W : Assn} {r : Value} {meth f : String} {v : Value}
    (hW : FrameFree W) (hent : MethodEntry W r meth [] (.var .ivar f))
    (hv : ∀ m, W m → ivarOf m.heap r f = v) :
    Spec W meth (List (String × Value)) (fun L s args m => s = r ∧ args = [] ∧ LocalsAt L m)
      (fun L _ _ w m => w = v ∧ LocalsAt L m) := by
  rintro L m site rv args hk hc hw ⟨hr, rfl, hL⟩
  rw [hr]
  obtain ⟨fr, rest, hself, -, -, hinv⟩ := hent m site [] hw rfl
  have hcur : (enter m fr (.var .ivar f)).currentFrame = fr := by
    simp [enter, Machine.currentFrame]
  refine ⟨ivarOf m.heap r f,
    { m with frames := m.frames.push fr, ctl := .value (ivarOf m.heap r f), kont := [] },
    ⟨_, hinv, ?_⟩, hc, rfl, hW _ (m.frames.push fr) m.stack hw, (hv _ hw : ivarOf (idle m).heap r f = v),
    LocalsAt.append hL rfl #[fr] (by simp [idle])⟩
  refine Finishes.step rfl (step_ivar_of _ f rfl) (Finishes.step rfl ?_ (Finishes.here rfl))
  rw [hcur, hself]
  simp [enter, Interp.stepFn, Interp.applyKont, Interp.withCtl, hk]

/-! ## Forms a verification condition can be simplified with

A proof about object arguments reads a parameter (`LocalsAt.getLocal_eq`), calls a
field reader on it, and compares objects by their place (`slot_inj`). These are
stated so that `simp` does each, which is what `logic_vc` relies on. -/

@[simp] theorem slot_inj {m : Machine} {a b : Nat} : slot m a = slot m b ↔ a = b := by
  simp [slot]

/-- The value `L` gives `x`, or `nil`. -/
def lookupL (L : List (String × Value)) (x : String) : Value :=
  ((L.find? (·.1 == x)).map (·.2)).getD .nil

theorem LocalsAt.getLocal_eq {m : Machine} {L : List (String × Value)} (h : LocalsAt L m)
    {x : String} (hx : (L.map (·.1)).contains x = true) : m.getLocal x = lookupL L x := by
  obtain ⟨p, hp⟩ : ∃ p, L.find? (·.1 == x) = some p := by
    cases hf : L.find? (·.1 == x) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 (List.contains_iff_mem.1 hx)
      exact absurd (by simpa using hyx) (hf y hy)
  have hpx : p.1 = x := by simpa using List.find?_some hp
  obtain ⟨y, v⟩ := p
  simp only at hpx
  subst hpx
  rw [h.getLocal hp, lookupL, hp]
  rfl

@[simp] theorem lookupL_nil (x : String) : lookupL [] x = .nil := rfl

@[simp] theorem lookupL_cons (y x : String) (v : Value) (L : List (String × Value)) :
    lookupL ((y, v) :: L) x = if y = x then v else lookupL L x := by
  by_cases h : y = x <;> simp [lookupL, List.find?_cons, h]

/-- The value a table of objects and fields gives the object `r`, or `nil`. -/
noncomputable def fieldAt : List (Value × Value) → Value → Value
  | [], _ => .nil
  | (k, v) :: t, r => open Classical in if r = k then v else fieldAt t r

@[simp] theorem fieldAt_slot_self {m : Machine} {i : Nat} {v : Value} {t : List (Value × Value)} :
    fieldAt ((slot m i, v) :: t) (slot m i) = v := by
  simp [fieldAt]

@[simp] theorem fieldAt_slot_ne {m : Machine} {i j : Nat} {v : Value} {t : List (Value × Value)}
    (h : i ≠ j) : fieldAt ((slot m i, v) :: t) (slot m j) = fieldAt t (slot m j) := by
  simp [fieldAt, Ne.symm h]

theorem fieldAt_of_mem {t : List (Value × Value)} (hd : (t.map (·.1)).Nodup) {r v : Value}
    (h : (r, v) ∈ t) : fieldAt t r = v := by
  induction t with
  | nil => simp at h
  | cons kv t ih =>
    obtain ⟨k, w⟩ := kv
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [fieldAt]
    · have hr : r ≠ k := fun e => hd.1 ⟨(r, v), h, e⟩
      simp [fieldAt, hr, ih hd.2 h]

/-- **A field reader on any of several objects**: from one specification per
    object, its `(object, field value)` in `t`. The precondition is that the
    receiver is one of them, and the postcondition that the answer is its field,
    both in forms `simp` decides for objects in their places. The ghost is the
    caller's locals. -/
theorem fields_reader_spec {W : Assn} {meth : String} (t : List (Value × Value))
    (hd : (t.map (·.1)).Nodup)
    (h : ∀ r v, (r, v) ∈ t → Spec W meth (List (String × Value))
      (fun L s args m => s = r ∧ args = [] ∧ LocalsAt L m) (fun L _ _ w m => w = v ∧ LocalsAt L m)) :
    Spec W meth (List (String × Value))
      (fun L s args m => s ∈ t.map (·.1) ∧ args = [] ∧ LocalsAt L m)
      (fun L s _ w m => w = fieldAt t s ∧ LocalsAt L m) := by
  rintro L m site r args hk hc hw ⟨hr, hargs, hL⟩
  obtain ⟨⟨r', v⟩, hmem, rfl⟩ := List.mem_map.1 hr
  obtain ⟨w, m', hrun, hc', hs, hw', hv, hL'⟩ := h r' v hmem L m site r' args hk hc hw ⟨rfl, hargs, hL⟩
  exact ⟨w, m', hrun, hc', hs, hw', by rw [hv, fieldAt_of_mem hd hmem], hL'⟩

end Books.ProgramLogic
