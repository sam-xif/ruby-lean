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
* `spec_of_body`: a triple for the body, from the parameters bound and `pre` to
  `post`, for every ghost, is a specification of the method. `pre` and `post` may
  read the heap but not the frames.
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
    ∃ (fr : Frame) (rest : List (String × Value)), fr.self = recv ∧ fr.localAlias = none ∧
      fr.locals = ps.zip args ++ rest ∧
      Interp.invoke m recv site meth args none [] = .next (enter m fr body)

/-- The frame the model's `enterUserMethod` makes for `md`, a method whose parameters
    are the required `ps` only: the parameters bound to the arguments, then the
    body's own locals bound to `nil`. A world's `MethodEntry` fact is checked against
    the model, so a difference here makes that fact fail to check, not hold falsely. -/
def methodFrame (recv : Value) (meth : String) (md : MethodDef) (ps : List String)
    (args : List Value) : Frame :=
  { self := recv, locals := ps.zip args ++ md.declared.map (fun n => (n, Value.nil)),
    defmod := md.definee.getD md.owner, methodOwner := some md.owner,
    definitionFrame := md.definitionFrame, kind := .method, meth := md.superName.getD meth,
    superScope := md.superScope, runParams := md.params, runFromDM := md.fromBlock,
    cref := md.cref, captured := md.capturedFrame, libraryOrigin := md.fromPrelude }

/-- A `MethodEntry` fact, from the dispatch entering `methodFrame`. -/
theorem MethodEntry.of_frame {W : Assn} {r : Value} {meth : String} {ps : List String}
    {body : Expr} (md : MethodDef)
    (h : ∀ (m : Machine) (site : SendSite) (args : List Value), W (idle m) →
      args.length = ps.length →
      Interp.invoke m r site meth args none [] = .next (enter m (methodFrame r meth md ps args) body)) :
    MethodEntry W r meth ps body :=
  fun m site args hw hlen => ⟨_, _, rfl, rfl, rfl, h m site args hw hlen⟩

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

/-- The current frame is ready for locals, and its locals hold `L`: after bindings
    of other names (`pre`), and before any others. A body starts with its
    parameters so; a call that only pushes a frame of its own and returns keeps it,
    so the caller's parameters are known after the call; and binding a name outside
    `L` keeps it too (`LocalsAt.setLocal`), so a temporary does not lose them. -/
def LocalsAt (L : List (String × Value)) : Assn := fun m =>
  FrameReady m ∧ ∃ pre rest, (frameOf m).locals = pre ++ L ++ rest ∧
    ∀ p ∈ pre, ∀ q ∈ L, p.1 ≠ q.1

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

/-- **A method's specification, from its body.** If calling the method on `r` enters
    its body with the parameters bound and `self` the receiver, and for every ghost the body returns from
    `pre` to `post`, then the method meets the specification `pre`, `post` on `r`.
    `pre` and `post` must not depend on the frames (`FrameFree`), since the body
    runs in a frame of its own: they are about the arguments, the result and the
    heap. -/
theorem spec_of_body_self {W : Assn} {r : Value} {meth : String} {ps : List String}
    {body : Expr} {G : Type} {pre : G → List Value → Assn} {post : G → List Value → Post}
    (hW : FrameFree W) (hpreF : ∀ g args, FrameFree (pre g args))
    (hpostF : ∀ g args v, FrameFree (post g args v)) (hps : ps.Nodup)
    (hent : MethodEntry W r meth ps body)
    (hlen : ∀ g args m, pre g args m → args.length = ps.length)
    (hbody : ∀ g args, Triple W (fun m => Entered ps args m ∧ LocalsAt (ps.zip args) m ∧
      m.currentFrame.self = r ∧ pre g args m) body (post g args)) :
    Spec W meth G (fun g v args m => v = r ∧ pre g args m) (fun g _ args => post g args) := by
  rintro g m site _ args hk hc hw ⟨rfl, hpre⟩
  obtain ⟨fr, rest, hself, hal, hloc, hinv⟩ := hent m site args hw (hlen _ _ _ hpre)
  let m₁ : Machine := { m with frames := m.frames.push fr, stack := m.frames.size :: m.stack }
  have hw₁ : W (idle m₁) := hW _ _ _ hw
  have hfr : frameOf (idle m₁) = fr := by simp [m₁, idle, frameOf]
  have hready : FrameReady (idle m₁) := ⟨by simp [m₁, idle], by
    show (frameOf (idle m₁)).localAlias = none; rw [hfr]; exact hal⟩
  obtain ⟨v, m₂, f₂, hc₂, hs₂, hw₂, hq₂⟩ :=
    hbody g args m₁ hc hw₁
      ⟨entered_of_frame hready hps (by rw [hfr]; exact hloc),
        ⟨hready, [], rest, by rw [hfr, List.nil_append]; exact hloc, by simp⟩,
        by simpa [m₁, idle, Machine.currentFrame] using hself, hpreF _ _ _ _ _ hpre⟩
  have henter : enter m fr body = pushK [.frameK m.frames.size] (evalIn m₁ body) := by
    simp [enter, pushK, evalIn, m₁, hk]
  refine ⟨v, { m₂ with ctl := .value v, kont := [], stack := m.stack }, ⟨_, hinv, ?_⟩, hc₂, rfl,
    hW _ m₂.frames m.stack hw₂, hpostF _ _ _ _ m₂.frames m.stack hq₂⟩
  rw [henter]
  refine Finishes.pushK _ (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl)
    hc f₂ hc₂ (Finishes.step rfl ?_ (Finishes.here rfl))
  simp [deliverA, Answer.ctl, Interp.stepFn, Interp.applyKont, hs₂, m₁, Interp.withCtl]

/-- The same, for a body that does not read `self`. -/
theorem spec_of_body {W : Assn} {r : Value} {meth : String} {ps : List String}
    {body : Expr} {G : Type} {pre : G → List Value → Assn} {post : G → List Value → Post}
    (hW : FrameFree W) (hpreF : ∀ g args, FrameFree (pre g args))
    (hpostF : ∀ g args v, FrameFree (post g args v)) (hps : ps.Nodup)
    (hent : MethodEntry W r meth ps body)
    (hlen : ∀ g args m, pre g args m → args.length = ps.length)
    (hbody : ∀ g args, Triple W (fun m => Entered ps args m ∧ pre g args m) body (post g args)) :
    Spec W meth G (fun g v args m => v = r ∧ pre g args m) (fun g _ args => post g args) :=
  spec_of_body_self hW hpreF hpostF hps hent hlen fun g args m hc hw hp =>
    hbody g args m hc hw ⟨hp.1, hp.2.2.2⟩

end Books.ProgramLogic
