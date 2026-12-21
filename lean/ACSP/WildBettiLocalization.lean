import ACSP.BettiCentralComparison
import ACSP.WildTraceSeparation
import ACSP.FiniteWeilCharacter

/-! # Localization at regular torus parameters on finite Betti cohomology -/
namespace ACSP.Picard.Sim.WildTraceCenter
open Filter CosetInduction Ball Ball.FiniteComparison LocalInertia
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A}
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {T : PullSystem t I k B} (P : WildTraceCenter t I k)
attribute [local instance] WildTraceCenter.ringZ

def finiteVanishing (e : T.Descent) : Prop :=
  ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
    (RingHom.ker (P.eval (diag.comp r))).IsMaximal →
    ∃ᶠ q in atTop, e.localizedZero q (centralOp P.center q) (P.eval (diag.comp r))

theorem finite_iff (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    (f : FiniteComparison S T) (d : S.Descent) (e : T.Descent)
    (onto : ∀ q, Function.Surjective (f.map q (full_neat_pro q))) :
    P.finiteVanishing e ↔ P.vanishes S := by
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  constructor
  · intro h r hr m hm eq
    subst m
    rw [← spectral_denominators]
    exact f.tower_zero d e P.center _ (h r hr (finite_weil_torus F hr.smooth) hm)
  intro v r hr _ hm
  let _ : (RingHom.ker (P.eval (diag.comp r))).IsMaximal := hm
  have z : Subsingleton (LocalizationAt (P.eval (diag.comp r)) S.Limit) := by
    unfold LocalizationAt
    rw [spectral_denominators]
    exact v r hr _ rfl
  exact (Eventually.of_forall (f.finite_zero d e P.center _ onto z)).frequently

end
end ACSP.Picard.Sim.WildTraceCenter
