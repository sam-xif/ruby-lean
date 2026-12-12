import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes
import Books.ProgramLogic.World

/-!
# Integer operators

`a op b`, for a binary operator whose world fact `IntBinop W op f` holds: evaluate
the receiver `a`, then the argument `b`, and if both are Integers `x` and `y` the
send is `f x y`. One rule covers `+ - * < <= > >= ==` and any other operator a
world provides the fact for.

The argument must be an ordinary expression (`PlainArg`): a splat, keyword
arguments or `...` take another path through argument evaluation.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- An argument that is evaluated as itself: not a splat, keywords or `...`. -/
def PlainArg : Expr → Prop
  | .splat _ | .kwargs _ | .fwd => False
  | _ => True

/-- The call-site kind of an explicit receiver, as `evalExpr` decides it. -/
def siteOf (r : Expr) : SendSite := match r with | .self' => .selfRecv | _ => .explicit

theorem catchFree_recvK (op : String) (args : List Expr) (blk : PendingBlk) (site : SendSite) :
    CatchFree [Kont.recvK op args blk site] := by
  intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl

theorem catchFree_argsK (recv : Value) (site : SendSite) (op : String) (acc : List Value)
    (rest : List Expr) (blk : PendingBlk) :
    CatchFree [Kont.argsK recv site op acc rest blk] := by
  intro k hk; simp only [List.mem_singleton] at hk; subst hk; rfl

theorem send_step (m : Machine) (a : Expr) (op : String) (es : List Expr) :
    Interp.stepFn (resume m (.send (some a) op es none)) =
      .next (pushK [.recvK op es .none (siteOf a)] (resume m a)) := by
  cases a <;> rfl

theorem startArgs_plain (m : Machine) (recv : Value) (site : SendSite) (op : String)
    (acc : List Value) (b : Expr) (rest : List Expr) (blk : PendingBlk) (hb : PlainArg b) :
    Interp.startArgs m recv site op acc (b :: rest) blk =
      .next { m with ctl := .eval b, kont := .argsK recv site op acc rest blk :: m.kont } := by
  cases b <;> first | rfl | exact absurd hb id

def int_binop : Rule where
  name := "int_binop"
  form J := ∀ W P (A : Post) (B : Value → Post) Q op (f : Int → Int → Value) a b,
    IntBinop W op f → PlainArg b →
    J W P a A → (∀ v, J W (A v) b (B v)) →
    (∀ v w m, B v w m → ∃ x y, v = .int x ∧ w = .int y ∧ Q (f x y) m) →
    J W P (.send (some a) op [b] none) Q
  sem := by
    intro W P A B Q op f a b hop hb ha hbt hq m hc hw hp
    obtain ⟨v, m₁, f₁, hc₁, hs₁, hw₁, hA⟩ := ha m hc hw hp
    obtain ⟨w, m₂, f₂, hc₂, hs₂, hw₂, hB⟩ := hbt v (idle m₁) hc₁ hw₁ hA
    obtain ⟨x, y, rfl, rfl, hQ⟩ := hq _ _ _ hB
    refine ⟨f x y, { m₂ with ctl := .value (f x y), kont := [] }, ?_, hc₂, hs₂.trans hs₁, hw₂, hQ⟩
    refine Finishes.step rfl (send_step m a op [b]) ?_
    refine Finishes.pushK _ (catchFree_recvK _ _ _ _) hc f₁ hc₁ ?_
    refine Finishes.step
      (m₁ := pushK [.argsK (.int x) (siteOf a) op [] [] .none] (resume m₁ b)) rfl
      (startArgs_plain _ _ _ _ _ b [] _ hb) ?_
    refine Finishes.pushK _ (catchFree_argsK _ _ _ _ _ _) hc₁ f₂ hc₂ ?_
    refine Finishes.step rfl (hop { m₂ with ctl := .value (.int y), kont := [] } _ x y hw₂) ?_
    exact Finishes.here rfl

end Books.ProgramLogic
