import Books.ProgramLogic.Method
import Books.ProgramLogic.Rules.Const
import Books.Contracts.Denotation

/-!
# From triples to a contract

A contract in the typed form (`Books/Contracts/Denotation.lean`) says, of a machine
`m` and arguments `args`: if the arguments have their types and the precondition
accepts, the call returns a value of the return type and the postcondition accepts.
Each of the three programs runs from `bindIn`, a fresh top-level frame with its
parameters bound. `holdsAt_of_triples` proves that statement from one triple per
program, each from the frame `bindIn` makes (`Entered`, and `TopLevel` for the
call):

* the precondition's triple says what its accepting means: a truthy value implies
  `Pin`. A run is deterministic (`returns_det`), so the run the statement assumes is
  the one the triple describes;
* the call's triple, given `Pin`, gives a result with `R`, which implies the
  return type;
* the postcondition's triple, given `R` of the result, returns a truthy value.

What is known of the starting machine beyond the world (`I`: what the array
arguments hold, for one) is passed to the precondition's and the call's triples.

The world `W` must not depend on the frames, since each program runs in a frame of
its own.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness Books.Contracts Books.Contracts.Denotation

/-- A machine returns at most one value. -/
theorem returns_det {m m₁ m₂ : Machine} {v w : Value} (h₁ : Returns m v m₁)
    (h₂ : Returns m w m₂) : v = w := by
  obtain ⟨f, hf⟩ := h₂
  rcases h₁.run_eq f with h | ⟨_, h⟩ <;> rw [h] at hf <;> cases hf
  rfl

/-- `bindIn` starts its program as `evalIn` does. -/
theorem bindIn_eq_resume (m : Machine) (names : List String) (args : List Value) (e : Expr) :
    bindIn m names args e = evalIn (bindIn m names args e) e := rfl

theorem frameOf_bindIn (m : Machine) (names : List String) (args : List Value) (e : Expr) :
    frameOf (idle (bindIn m names args e)) =
      { self := .ref Boot.mainId, defmod := Boot.objectId, kind := .toplevel,
        cref := [Boot.objectId], locals := names.zip args } := by
  simp [bindIn, idle, frameOf]

theorem entered_bindIn (m : Machine) {names : List String} (args : List Value) (e : Expr)
    (hn : names.Nodup) : Entered names args (idle (bindIn m names args e)) := by
  refine entered_of_frame (rest := []) ⟨by simp [bindIn, idle], ?_⟩ hn ?_
  · show (frameOf _).localAlias = none; rw [frameOf_bindIn]
  · rw [frameOf_bindIn]; simp

theorem localsAt_bindIn (m : Machine) (names : List String) (args : List Value) (e : Expr) :
    LocalsAt (names.zip args) (idle (bindIn m names args e)) :=
  ⟨⟨by simp [bindIn, idle], by show (frameOf _).localAlias = none; rw [frameOf_bindIn]⟩,
    [], [], by rw [frameOf_bindIn]; simp, by simp⟩

theorem topLevel_bindIn (m : Machine) (names : List String) (args : List Value) (e : Expr) :
    TopLevel (idle (bindIn m names args e)) := by
  simp [TopLevel, bindIn, idle, Machine.currentFrame]

/-- **A contract, from triples for its three programs.** `I` is what is known of the
    starting machine `m` (its arguments' contents, say), and `R` what the call
    establishes of its result; both are about the heap, not the frames. Each
    program starts with its parameters bound, as `Entered` and as the first locals
    of its frame (`LocalsAt`), which a program that calls a method reads its
    parameters through afterwards. -/
theorem holdsAt_of_triples_locals {W : Assn} (hW : FrameFree W) {m : Machine} (hc : RootClean m)
    (hw : W (idle m)) {args : List Value} {params : List Checker.Ty} {ret : Checker.Ty}
    {call pre post : Expr} {preParams postParams : List String}
    (I : Assn) (hIF : FrameFree I) (hI : I (idle m)) (Pin : Prop) (R : Post)
    (hRF : ∀ v, FrameFree (R v))
    (hpren : preParams.Nodup) (hpostn : postParams.Nodup) (hargn : (argNames args.length).Nodup)
    (hpre : Typed m params args →
      Triple W (fun m => Entered preParams args m ∧ LocalsAt (preParams.zip args) m ∧ I m) pre
        (fun v _ => v.truthy = true → Pin))
    (hcall : Typed m params args → Pin →
      Triple W (fun m => TopLevel m ∧ Entered (argNames args.length) args m ∧
        LocalsAt ((argNames args.length).zip args) m ∧ I m) call R)
    (hret : ∀ m v, R v (idle m) → denM ret m v)
    (hpost : ∀ v, Triple W (fun m => Entered postParams (args ++ [v]) m ∧
      LocalsAt (postParams.zip (args ++ [v])) m ∧ R v m) post (fun w _ => w.truthy = true)) :
    HoldsAt m args params ret call preParams pre postParams post := by
  rintro htyped ⟨v₀, m₀, hr₀, ht₀⟩
  obtain ⟨v₁, m₁, f₁, -, -, -, hq₁⟩ := hpre htyped (bindIn m preParams args pre) hc
    (hW _ _ _ hw) ⟨entered_bindIn m args pre hpren, localsAt_bindIn m _ args pre, hIF _ _ _ hI⟩
  have hpin : Pin := hq₁ (returns_det hr₀ f₁.returns ▸ ht₀)
  obtain ⟨v, m', f, hc', -, hw', hR⟩ := hcall htyped hpin (bindIn m _ args call) hc
    (hW _ _ _ hw)
    ⟨topLevel_bindIn m _ args call, entered_bindIn m args call hargn,
      localsAt_bindIn m _ args call, hIF _ _ _ hI⟩
  obtain ⟨w, m'', f', -, -, -, hq'⟩ := hpost v (bindIn m' postParams (args ++ [v]) post)
    hc' (hW _ _ _ hw') ⟨entered_bindIn m' _ post hpostn,
    localsAt_bindIn m' _ _ post, hRF _ _ _ _ hR⟩
  exact ⟨v, m', f.returns, hret _ _ hR, w, m'', f'.returns, hq'⟩

/-- The same, for programs that do not need `LocalsAt`. -/
theorem holdsAt_of_triples {W : Assn} (hW : FrameFree W) {m : Machine} (hc : RootClean m)
    (hw : W (idle m)) {args : List Value} {params : List Checker.Ty} {ret : Checker.Ty}
    {call pre post : Expr} {preParams postParams : List String}
    (I : Assn) (hIF : FrameFree I) (hI : I (idle m)) (Pin : Prop) (R : Post)
    (hRF : ∀ v, FrameFree (R v))
    (hpren : preParams.Nodup) (hpostn : postParams.Nodup) (hargn : (argNames args.length).Nodup)
    (hpre : Typed m params args →
      Triple W (fun m => Entered preParams args m ∧ I m) pre (fun v _ => v.truthy = true → Pin))
    (hcall : Typed m params args → Pin →
      Triple W (fun m => TopLevel m ∧ Entered (argNames args.length) args m ∧ I m) call R)
    (hret : ∀ m v, R v (idle m) → denM ret m v)
    (hpost : ∀ v, Triple W (fun m => Entered postParams (args ++ [v]) m ∧ R v m) post
      (fun w _ => w.truthy = true)) :
    HoldsAt m args params ret call preParams pre postParams post :=
  holdsAt_of_triples_locals hW hc hw I hIF hI Pin R hRF hpren hpostn hargn
    (fun ht m hc hw hp => hpre ht m hc hw ⟨hp.1, hp.2.2⟩)
    (fun ht hpin m hc hw hp => hcall ht hpin m hc hw ⟨hp.1, hp.2.1, hp.2.2.2⟩) hret
    (fun v m hc hw hp => hpost v m hc hw ⟨hp.1, hp.2.2⟩)

end Books.ProgramLogic
