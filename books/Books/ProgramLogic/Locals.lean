import Books.ProgramLogic.Triple
import Books.TypeSoundness.Denotation.Local

/-!
# Local variables in assertions

`Machine.getLocal` and `Machine.setLocal` read and write a local of the running
frame, following `for`'s alias and a block's captured frames. Both look only at
the frames and the frame stack, so they do not see what is in flight: reading a
local of `idle m` is reading it of `m`, and binding one commutes with clearing the
control (`getLocal_ctl`, `setLocal_ctl`).

Reading back a local just bound needs the running frame to exist and not to be a
`for` alias (`FrameReady`), which binding keeps. Binding one local leaves the
others as they were (`getLocal_setLocal_ne`, from the type-soundness book).
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

section
variable {m m' : Machine} (hf : m.frames = m'.frames)
include hf

theorem localFrameId_go_congr : ∀ fuel fid,
    Machine.localFrameId.go m fid fuel = Machine.localFrameId.go m' fid fuel := by
  intro fuel
  induction fuel with
  | zero => intro fid; rfl
  | succ n ih => intro fid; simp only [Machine.localFrameId.go, hf, ih]

theorem localFrameId_congr (fid : FrameId) : m.localFrameId fid = m'.localFrameId fid := by
  simp only [Machine.localFrameId, localFrameId_go_congr hf, hf]

theorem getLocal_go_congr (x : String) : ∀ fuel fid,
    Machine.getLocal.go m x fid fuel = Machine.getLocal.go m' x fid fuel := by
  intro fuel
  induction fuel with
  | zero => intro fid; rfl
  | succ n ih => intro fid; simp only [Machine.getLocal.go, localFrameId_congr hf, hf, ih]

theorem setLocal_owner_congr (x : String) (start : FrameId) : ∀ fuel fid,
    Machine.setLocal.owner m x start fid fuel = Machine.setLocal.owner m' x start fid fuel := by
  intro fuel
  induction fuel with
  | zero => intro fid; rfl
  | succ n ih => intro fid; simp only [Machine.setLocal.owner, localFrameId_congr hf, hf, ih]

theorem getLocal_congr (hs : m.stack = m'.stack) (x : String) : m.getLocal x = m'.getLocal x := by
  simp only [Machine.getLocal, getLocal_go_congr hf, hf, hs]

end

theorem getLocal_ctl (m : Machine) (c : Ctl) (k : List Kont) (x : String) :
    ({ m with ctl := c, kont := k } : Machine).getLocal x = m.getLocal x :=
  getLocal_congr (m := { m with ctl := c, kont := k }) (m' := m) rfl rfl x

theorem setLocal_ctl (m : Machine) (c : Ctl) (k : List Kont) (x : String) (v : Value) :
    ({ m with ctl := c, kont := k } : Machine).setLocal x v =
      { m.setLocal x v with ctl := c, kont := k } := by
  have h₁ := localFrameId_congr (m := { m with ctl := c, kont := k }) (m' := m) rfl
  have h₂ := setLocal_owner_congr (m := { m with ctl := c, kont := k }) (m' := m) rfl x
  simp only [Machine.setLocal, h₁, h₂]

theorem getLocal_idle (m : Machine) (x : String) : (idle m).getLocal x = m.getLocal x :=
  getLocal_ctl m _ _ x

theorem idle_setLocal (m : Machine) (x : String) (v : Value) :
    idle (m.setLocal x v) = (idle m).setLocal x v :=
  (setLocal_ctl m _ _ x v).symm

/-- The running frame exists and is not an alias for another. A method body's
    frame is one. -/
def FrameReady (m : Machine) : Prop :=
  m.stack.headD 0 < m.frames.size ∧ (m.frames.getD (m.stack.headD 0) default).localAlias = none

theorem frameReady_setLocal (m : Machine) (x : String) (v : Value) :
    FrameReady (m.setLocal x v) ↔ FrameReady m := by
  rw [FrameReady, FrameReady, Checker.Soundness.setLocal_eq_setAt,
    Checker.Soundness.setAt_framesSize, Checker.Soundness.setAt_stack,
    Checker.Soundness.setAt_localAlias]

theorem FrameReady.setLocal {m : Machine} (h : FrameReady m) (x : String) (v : Value) :
    FrameReady (m.setLocal x v) :=
  (frameReady_setLocal m x v).2 h

theorem getLocal_setLocal_self {m : Machine} (h : FrameReady m) (x : String) (v : Value) :
    (m.setLocal x v).getLocal x = v :=
  Checker.Soundness.getLocal_setLocal_self m x v h.1 h.2

theorem getLocal_setLocal_ne (m : Machine) {x y : String} (v : Value) (hy : y ≠ x) :
    (m.setLocal x v).getLocal y = m.getLocal y :=
  Checker.Soundness.getLocal_setLocal_ne m x v hy

/-- Two machines with the same frames and stack have the same locals: a call that
    leaves both as they were keeps the caller's locals. -/
theorem getLocal_of_frames {m m' : Machine} (hf : m'.frames = m.frames) (hs : m'.stack = m.stack)
    (x : String) : m'.getLocal x = m.getLocal x :=
  getLocal_congr hf hs x

theorem frameReady_of_frames {m m' : Machine} (hf : m'.frames = m.frames)
    (hs : m'.stack = m.stack) (h : FrameReady m) : FrameReady m' := by
  unfold FrameReady; rw [hf, hs]; exact h

/-- Binding a local changes only the frames. -/
@[simp] theorem setLocal_heap (m : Machine) (x : String) (v : Value) :
    (m.setLocal x v).heap = m.heap := rfl

@[simp] theorem setLocal_stack (m : Machine) (x : String) (v : Value) :
    (m.setLocal x v).stack = m.stack := rfl

end Books.ProgramLogic
