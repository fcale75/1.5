import ACSP.FullTowerAction
import ACSP.NeatSurfaceComparison
import ACSP.SpectralConjugation

/-! # Using localized vanishing on the full tower at the auxiliary prime -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

namespace LocalTower
open LocalLevel
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (D : LocalTower t I k A) [Fintype I]
local notation "K" => LocalLevel.principal t I

attribute [local instance] SpectralData.ringZ
variable (P : SpectralData t I k)

/-- The conclusion needed from generic vanishing in degree one, with level
away from t held fixed and all compact open subgroups at t allowed. -/
def vanishes : Prop :=
  let _ : Module P.Z D.Limit := Module.compHom D.Limit (P.center.act D.rep D.smooth)
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η →
    (∃ w ∈ LocalInertia.weilWild t, torusParameter η w ≠ 1) →
    Subsingleton (LocalizationAt (P.eval (toralImage η)) D.Limit)

theorem restrict_vanishing (van : D.vanishes P) : P.vanishes D.restriction := by
  let _ : Module P.Z D.Limit := Module.compHom D.Limit (P.center.act D.rep D.smooth)
  let _ : Module P.Z D.restriction.Limit := Module.compHom D.restriction.Limit
    (P.center.act D.restriction.rep D.restriction.smooth)
  let f : D.restriction.Limit →ₗ[P.Z] D.Limit := {
    toFun := D.toFull
    map_add' := D.toFull.map_add
    map_smul' := P.center.natural _ _ D.restriction.smooth D.smooth D.toFull D.intertwine }
  intro η gen wild
  exact localized_injection (P.eval (toralImage η)) f D.injective (van η gen wild)

theorem compared {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (f : FiniteComparison S D.restriction) (van : D.vanishes P) :
    Away.Quadratic.compared t S P :=
  ⟨fun q => A (K q),inferInstance,inferInstance,D.restriction,⟨f⟩,D.restrict_vanishing P van⟩

end LocalTower

end
end ACSP.Picard.Sim.Ball
