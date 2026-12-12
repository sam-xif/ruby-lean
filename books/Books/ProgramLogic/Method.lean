import Books.ProgramLogic.Spec
import Books.ProgramLogic.Locals

/-!
# Methods of the program

A method of the program is proved once, from its body, and used at every call
through its specification (`Spec.lean`).

* `MethodEntry W recv meth ps body`: in every machine of the world, calling `meth`
  on `recv` with one argument per parameter `ps` enters `body` (`enter`): it pushes a
  frame whose first locals are the parameters bound to the arguments, and
  continues with the body. A world proves it per method, as it proves `IntBinop`.
* `Entered ps args`: the assertion the body starts from. The current frame is
  ready for locals, and each parameter is bound to its argument (`Binds`).
* `FrameFree W`: the world does not depend on the frames, so pushing and popping
  one keeps it.
* `spec_of_body`: a triple for the body, for every argument list `pre` allows,
  is a specification of the method.

The specification's pre- and postcondition are about the arguments and the result
only (`pre : List Value → Prop`), not about the heap: a method that reads or
changes objects needs a specification that says how, which this does not yet give.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- The machine that has entered a method: the frame `fr` pushed and current, the
    frame's boundary on the continuation, and the body next. -/
def enter (m : Machine) (fr : Frame) (body : Expr) : Machine :=
  { m with ctl := .eval body, kont := .frameK m.frames.size :: m.kont,
           frames := m.frames.push fr, stack := m.frames.size :: m.stack }

/-- Calling `meth` on `recv` enters `body`, with the parameters `ps` bound to the
    arguments in a new frame. -/
def MethodEntry (W : Assn) (recv : Value) (meth : String) (ps : List String) (body : Expr) :
    Prop :=
  ∀ (m : Machine) (site : SendSite) (args : List Value), W (idle m) →
    args.length = ps.length →
    ∃ (fr : Frame) (rest : List (String × Value)), fr.localAlias = none ∧
      fr.locals = ps.zip args ++ rest ∧
      Interp.invoke m recv site meth args none [] = .next (enter m fr body)

/-- Each name of `ps` is bound to the value at its place in `args`. -/
def Binds : List String → List Value → Assn
  | x :: xs, v :: vs => fun m => m.getLocal x = v ∧ Binds xs vs m
  | _, _ => fun _ => True

/-- The start of a body: locals can be bound, and the parameters are the arguments. -/
def Entered (ps : List String) (args : List Value) : Assn := fun m =>
  FrameReady m ∧ Binds ps args m

/-- The world does not depend on which frames there are or which is current. -/
def FrameFree (W : Assn) : Prop :=
  ∀ (m : Machine) (fs : Array Frame) (s : List FrameId), W m → W { m with frames := fs, stack := s }

/-- The current frame. -/
abbrev frameOf (m : Machine) : Frame := m.frames.getD (m.stack.headD 0) default

theorem getLocal_of_find {m : Machine} (h : FrameReady m) {x y : String} {v : Value}
    (hf : (frameOf m).locals.find? (·.1 == x) = some (y, v)) : m.getLocal x = v := by
  obtain ⟨-, ha⟩ := h
  unfold Machine.getLocal
  simp only [Machine.getLocal.go, Machine.localFrameId, Machine.localFrameId.go]
  rw [ha]
  simp only [hf]

theorem binds_of_locals {m : Machine} (h : FrameReady m) :
    ∀ (ps : List String) (args : List Value) (pre rest : List (String × Value)), ps.Nodup →
    (∀ x ∈ ps, ∀ p ∈ pre, p.1 ≠ x) → (frameOf m).locals = pre ++ ps.zip args ++ rest →
    Binds ps args m
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _ => trivial
  | x :: xs, v :: vs, pre, rest, hnd, hpre, hl => by
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    refine ⟨getLocal_of_find h (y := x) ?_, ?_⟩
    · rw [hl, List.append_assoc, List.find?_append, List.find?_eq_none.mpr]
      · simp
      · intro p hp; simpa using hpre x (by simp) p hp
    · refine binds_of_locals h xs vs (pre ++ [(x, v)]) rest hnd ?_ (by rw [hl]; simp)
      intro y hy p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpre y (by simp [hy]) p hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact fun e => hx (by simp only at e; rw [e]; exact hy)

/-- A frame whose first locals are `ps` bound to `args`, made current, is a body's
    start. -/
theorem entered_of_frame {m : Machine} {ps : List String} {args : List Value}
    {rest : List (String × Value)} (hr : FrameReady m) (hps : ps.Nodup)
    (hl : (frameOf m).locals = ps.zip args ++ rest) : Entered ps args m :=
  ⟨hr, binds_of_locals hr ps args [] rest hps (by simp) (by simpa using hl)⟩

/-- **A method's specification, from its body.** If calling the method enters its body
    with the parameters bound, and from every argument list `pre` allows the body
    returns a value with `post`, then the method meets the specification `pre`, `post`. -/
theorem spec_of_body {W : Assn} {recv : Value} {meth : String} {ps : List String}
    {body : Expr} {pre : List Value → Prop} {post : List Value → Value → Prop}
    (hW : FrameFree W) (hps : ps.Nodup) (hent : MethodEntry W recv meth ps body)
    (hlen : ∀ args, pre args → args.length = ps.length)
    (hbody : ∀ args, pre args → Triple W (Entered ps args) body (fun v _ => post args v)) :
    Spec W recv meth (fun args _ => pre args) (fun args v _ => post args v) := by
  intro m site args hk hc hw hpre
  obtain ⟨fr, rest, hal, hloc, hinv⟩ := hent m site args hw (hlen _ hpre)
  let m₁ : Machine := { m with frames := m.frames.push fr, stack := m.frames.size :: m.stack }
  have hw₁ : W (idle m₁) := hW _ _ _ hw
  have hfr : frameOf (idle m₁) = fr := by simp [m₁, idle, frameOf]
  have hready : FrameReady (idle m₁) := ⟨by simp [m₁, idle], by
    show (frameOf (idle m₁)).localAlias = none; rw [hfr]; exact hal⟩
  obtain ⟨v, m₂, f₂, hc₂, hs₂, hw₂, hq₂⟩ :=
    hbody args hpre m₁ hc hw₁ (entered_of_frame hready hps (by rw [hfr]; exact hloc))
  have henter : enter m fr body = pushK [.frameK m.frames.size] (resume m₁ body) := by
    simp [enter, pushK, resume, m₁, hk]
  refine ⟨v, { m₂ with ctl := .value v, kont := [], stack := m.stack }, ⟨_, hinv, ?_⟩, hc₂, rfl,
    ?_, hq₂⟩
  · rw [henter]
    refine Finishes.pushK _ (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl)
      hc f₂ hc₂ (Finishes.step rfl ?_ (Finishes.here rfl))
    simp [deliverA, Answer.ctl, Interp.stepFn, Interp.applyKont, hs₂, m₁, Interp.withCtl]
  · exact hW _ m₂.frames m.stack hw₂

end Books.ProgramLogic
