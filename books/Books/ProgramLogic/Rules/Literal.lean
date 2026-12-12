import Books.ProgramLogic.Rule
import Books.ProgramLogic.Finishes

/-!
# Literals

An integer, `true`, `false` or `nil` literal is its value, in one step that
changes nothing else (`value_step`). A string literal allocates a fresh String,
so its rule asks that allocation keep the world invariant.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore Checker.Soundness

/-- An expression that steps straight to a value, changing nothing else, has the
    triple `P ⊢ Q v`. -/
theorem value_step {W P : Assn} {e : Expr} {Q : Post} (v : Value)
    (hs : ∀ m, Interp.stepFn (evalIn m e) = .next { m with ctl := .value v, kont := [] })
    (h : ∀ m, P m → Q v m) : Triple W P e Q := by
  intro m hc hw hp
  exact ⟨v, _, Finishes.step rfl (hs m) (Finishes.here rfl), hc, rfl, hw, h _ hp⟩

def int_lit : Rule where
  name := "int_lit"
  form J := ∀ W P Q n, (∀ m, P m → Q (.int n) m) → J W P (.int n) Q
  sem := fun _ _ _ n => value_step (.int n) (fun _ => rfl)

def true_lit : Rule where
  name := "true_lit"
  form J := ∀ W P Q, (∀ m, P m → Q (.bool true) m) → J W P .tru Q
  sem := fun _ _ _ => value_step (.bool true) (fun _ => rfl)

def false_lit : Rule where
  name := "false_lit"
  form J := ∀ W P Q, (∀ m, P m → Q (.bool false) m) → J W P .fls Q
  sem := fun _ _ _ => value_step (.bool false) (fun _ => rfl)

def nil_lit : Rule where
  name := "nil_lit"
  form J := ∀ W P Q, (∀ m, P m → Q .nil m) → J W P .nil Q
  sem := fun _ _ _ => value_step .nil (fun _ => rfl)

def str_lit : Rule where
  name := "str_lit"
  form J := ∀ W P Q s,
    (∀ m, W m → W (Builtins.allocStr m s).2) →
    (∀ m, P m → Q (Builtins.allocStr m s).1 (Builtins.allocStr m s).2) →
    J W P (.str s) Q
  sem := by
    intro W P Q s hw' h m hc hw hp
    exact ⟨_, _, Finishes.step rfl rfl (Finishes.here rfl), hc, rfl, hw' _ hw, h _ hp⟩

end Books.ProgramLogic
