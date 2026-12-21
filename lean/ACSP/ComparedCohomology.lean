import ACSP.NeatComparison

/-! # Passing from localized vanishing to ordinary cohomology at finite level -/
namespace ACSP.Picard.Sim.Ball
open Filter CosetInduction
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A} {V : Type} [AddCommGroup V] [Module k V]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
attribute [local instance] SpectralData.ringZ
local notation "G" => GroupAt ℚ_[t] I

/-- A smooth representation receiving the comparison maps at neat levels.
In the application this is ordinary degree-one cohomology of the geometric tower. -/
structure ComparedCohomology (S : PullSystem t I k A) where
  space : Type
  [add : AddCommGroup space]
  [module : Module k space]
  action : GroupAt ℚ_[t] I →* space ≃ₗ[k] space
  smooth : Smooth action
  comparison : NeatComparison S action

attribute [local instance] ComparedCohomology.add ComparedCohomology.module

namespace ComparedCohomology
variable (H : ComparedCohomology S) (P : SpectralData t I k)

def vanishes : Prop :=
  letI : Module P.Z H.space := Module.compHom H.space (P.center.act H.action H.smooth)
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η →
    (∃ w ∈ LocalInertia.weilWild t, torusParameter η w ≠ 1) →
    Subsingleton (LocalizationAt (P.eval (toralImage η)) H.space)

theorem finite_vanishing (van : H.vanishes P) :
    PullSystem.Descent.heckeVanishing S P := by
  let _ : Module P.Z H.space := Module.compHom H.space (P.center.act H.action H.smooth)
  intro η gen wild
  apply Eventually.frequently
  apply Eventually.of_forall
  intro q x
  let v := H.comparison.image q x
  have eq : LocalizedModule.mk v (1 : denominators (P.eval (toralImage η))) =
      LocalizedModule.mk (0 : H.space) 1 := (van η gen wild).elim _ _
  obtain ⟨z,h⟩ := LocalizedModule.mk_eq.mp eq
  rw [one_smul,one_smul,smul_zero] at h
  exact ⟨z.val,z.property,H.comparison.pullbacks P H.smooth q x z.val h⟩

end ComparedCohomology

end
end ACSP.Picard.Sim.Ball

