import Books.ProgramLogic.Triple

/-!
# Changing a triple's world

`Triple W P e Q` uses its world `W` twice: it is assumed of the machine the run
starts from and guaranteed of the machine it ends at (`triple_world_iff`). So a
triple does not carry over to a weaker world (`W ⊆ W'`): with `W = False` every
triple holds. Nor to a stronger one (`W' ⊆ W`) for free: `x = 1` holds in the
world `True` and breaks the world "the local `x` is 0". What does hold:

* **Narrowing** (`triple_world_narrow`): a stronger world `W' ⊆ W`, if the triple
  also carries `W'` from start to end.
* **Enlarging** (`triple_world_union_excluded`): any `X` can be added to the
  world if the precondition excludes it. The opposite trade to narrowing: the
  world grows, and runs may start in less of it.
* **Framing** (`triple_world_frame`): if `e` only *extends* the machine it starts
  from, by any relation `Ext`, then any assertion `F` that extensions keep
  (`Stable Ext F`) can be added to the world. This is how a judgment proved in a
  small world goes into a larger program: what the larger program adds to the
  world must be stable under what `e` does.
* **Union** (`triple_world_union`): the worlds a triple holds in are closed under
  union. A start machine is in one of them, and that world's triple returns the
  run to it.
* **The weakest world** (`weakestWorld`): so for each `P`, `e` and `Q` there is a
  largest world, under inclusion, in which the triple holds: the union of all of
  them. It holds every machine outside `P`, since no run is asked of it
  (`weakestWorld_of_not_pre`). Not proved here, but why it is a definition and
  not a procedure: a machine in `P` is in it when the run of `e` from it, from
  where that ends, and so on, each ends in `Q`, so membership is undecidable.
  With `P` the one machine `m₀` and `Q` true, `m₀` is in it exactly when `e`
  halts from `m₀`. A derivation gives a smaller world that can be written down
  instead: its side conditions about `W`.

The worlds of one triple have a top but are not closed downward; narrowing and
framing say which smaller worlds stay among them.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

/-- The world is a conjunct of the precondition and of the postcondition. -/
theorem triple_world_iff (W P : Assn) (e : Expr) (Q : Post) :
    Triple W P e Q ↔
      Triple (fun _ => True) (fun m => W m ∧ P m) e (fun v m => W m ∧ Q v m) := by
  constructor
  · intro h m hc _ ⟨hw, hp⟩
    obtain ⟨v, m', hf, hc', hs, hw', hq⟩ := h m hc hw hp
    exact ⟨v, m', hf, hc', hs, trivial, hw', hq⟩
  · intro h m hc hw hp
    obtain ⟨v, m', hf, hc', hs, -, hw', hq⟩ := h m hc trivial ⟨hw, hp⟩
    exact ⟨v, m', hf, hc', hs, hw', hq⟩

/-- **Narrowing the world** to `W' ⊆ W`, when the triple keeps `W'`. -/
theorem triple_world_narrow {W W' P : Assn} {e : Expr} {Q : Post} (hsub : ∀ m, W' m → W m)
    (h : Triple W (fun m => W' m ∧ P m) e (fun v m => W' m ∧ Q v m)) : Triple W' P e Q := by
  intro m hc hw hp
  obtain ⟨v, m', hf, hc', hs, -, hw', hq⟩ := h m hc (hsub _ hw) ⟨hw, hp⟩
  exact ⟨v, m', hf, hc', hs, hw', hq⟩

/-- **Enlarging the world** by any `X` that the precondition excludes: a start in
    the larger world and outside `X` is in `W`, and the end, in `W`, is in the
    larger world. -/
theorem triple_world_union_excluded {W P X : Assn} {e : Expr} {Q : Post}
    (h : Triple W P e Q) :
    Triple (fun m => W m ∨ X m) (fun m => P m ∧ ¬ X m) e Q := by
  intro m hc hw ⟨hp, hx⟩
  obtain ⟨v, m', hf, hc', hs, hw', hq⟩ := h m hc (hw.resolve_right hx) hp
  exact ⟨v, m', hf, hc', hs, Or.inl hw', hq⟩

/-- An assertion that every extension of the machine keeps. -/
def Stable (Ext : Machine → Machine → Prop) (F : Assn) : Prop :=
  ∀ m m', Ext m m' → F m → F m'

/-- **Framing the world.** If `e` ends at an extension of the machine it starts
    from, an assertion that extensions keep can be added to the world. -/
theorem triple_world_frame {W P F : Assn} {e : Expr} {Q : Post}
    {Ext : Machine → Machine → Prop}
    (h : ∀ m₀, Triple W (fun m => P m ∧ m = m₀) e (fun v m => Q v m ∧ Ext m₀ m))
    (hF : Stable Ext F) : Triple (fun m => W m ∧ F m) P e Q := by
  intro m hc ⟨hw, hf⟩ hp
  obtain ⟨v, m', hfin, hc', hs, hw', hq, hext⟩ := h (idle m) m hc hw ⟨hp, rfl⟩
  exact ⟨v, m', hfin, hc', hs, ⟨hw', hF _ _ hext hf⟩, hq⟩

/-- **Union.** A triple that holds in each world of a family holds in their union. -/
theorem triple_world_union {ι : Type} (W : ι → Assn) (P : Assn) (e : Expr) (Q : Post)
    (h : ∀ i, Triple (W i) P e Q) : Triple (fun m => ∃ i, W i m) P e Q := by
  intro m hc ⟨i, hw⟩ hp
  obtain ⟨v, m', hf, hc', hs, hw', hq⟩ := h i m hc hw hp
  exact ⟨v, m', hf, hc', hs, ⟨i, hw'⟩, hq⟩

/-- The weakest world in which `P e Q` holds: the union of all of them. -/
def weakestWorld (P : Assn) (e : Expr) (Q : Post) : Assn :=
  fun m => ∃ W : Assn, Triple W P e Q ∧ W m

/-- The triple holds in its weakest world. -/
theorem weakestWorld_triple (P : Assn) (e : Expr) (Q : Post) :
    Triple (weakestWorld P e Q) P e Q := by
  intro m hc ⟨W, hW, hw⟩ hp
  obtain ⟨v, m', hf, hc', hs, hw', hq⟩ := hW m hc hw hp
  exact ⟨v, m', hf, hc', hs, ⟨W, hW, hw'⟩, hq⟩

/-- Every world the triple holds in is inside its weakest world. -/
theorem weakestWorld_greatest {W P : Assn} {e : Expr} {Q : Post} (h : Triple W P e Q) :
    ∀ m, W m → weakestWorld P e Q m :=
  fun _ hw => ⟨W, h, hw⟩

/-- A machine outside the precondition is in the weakest world: no run is asked of it. -/
theorem weakestWorld_of_not_pre {P : Assn} {e : Expr} {Q : Post} {m : Machine}
    (hp : ¬ P m) : weakestWorld P e Q m := by
  refine ⟨(· = m), fun m₁ _ hw hp₁ => ?_, rfl⟩
  exact absurd (show P m from (show idle m₁ = m from hw) ▸ hp₁) hp

end Books.ProgramLogic
