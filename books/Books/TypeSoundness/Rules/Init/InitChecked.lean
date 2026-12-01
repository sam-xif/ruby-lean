import Books.TypeSoundness.Checker.Check.CheckInit
import Books.TypeSoundness.Rules.Init.InitBridge

/-! Initializer derivations mean the anchored fresh-receiver contract, not ordinary
Framed preservation. This fundamental lemma is generic in every class/body/annotation.
Both initializer families are interpreted through the rule registry. -/
set_option autoImplicit false
namespace Checker.Soundness.Typed
open RubyCore Checker Checker.Soundness

theorem initJudge_sem {κ κ' : Ctx} {Γ Γ' : Env} {I I' τ : Ty} {e : Checker.Expr}
    (h : InitJudge κ Γ I e τ κ' Γ' I') : SemInitA κ Γ I e τ κ' Γ' I' :=
  initJudge_certified h dsemFam (closed_target dclinks)

theorem _root_.Checker.Audit.CheckedInitializer.sem {κ : Ctx} {decl : Defn} (c : Audit.CheckedInitializer κ decl) :
    SemInitA κ c.params .ivar0 decl.body c.ret κ c.out c.fields := initJudge_sem (Audit.InitJudge.toRaw c.judged)

#print axioms initJudge_sem
open Checker.Audit in
#print axioms CheckedInitializer.sem
end Checker.Soundness.Typed
