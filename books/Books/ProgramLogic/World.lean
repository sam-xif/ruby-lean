import Books.ProgramLogic.Triple

/-!
# Facts a world invariant provides

A rule that depends on the program's world takes the fact it needs as a premise
about `W`. Each fact here is stated for every machine of the world, so a rule that
assumes it holds for every program whose world provides it.

* `IntBinop W op f`: in every machine of the world, sending `op` to the Integer
  `x` with the one argument `y` is the builtin. It is one step to the value
  `f x y`, and nothing else changes. This holds when no program has redefined
  `Integer#op` and the builtin is pure on integers.
* `TopConst W n v`: in every machine of the world, `Object`'s own constant `n` is
  `v`. A top-level `module`, `class` or constant assignment makes one.
-/
set_option autoImplicit false
namespace Books.ProgramLogic
open RubyCore

def IntBinop (W : Assn) (op : String) (f : Int → Int → Value) : Prop :=
  ∀ (m : Machine) (site : SendSite) (x y : Int), W (idle m) →
    Interp.invoke m (.int x) site op [.int y] none [] =
      .next { m with ctl := .value (f x y) }

def TopConst (W : Assn) (n : String) (v : Value) : Prop :=
  ∀ m : Machine, W (idle m) → constOwn m.heap Boot.objectId n = some v

theorem IntBinop.congr {W : Assn} {op : String} {f g : Int → Int → Value}
    (hfg : ∀ x y, f x y = g x y) (h : IntBinop W op f) : IntBinop W op g := by
  intro m site x y hw
  rw [← hfg]
  exact h m site x y hw

end Books.ProgramLogic
