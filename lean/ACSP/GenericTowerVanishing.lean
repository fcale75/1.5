import ACSP.TowerCentralSpecialization

/-! # The lower bound at infinite level suffices for every principal level -/
namespace ACSP.Picard.Sim.Ball
open Singular Filter CosetInduction LocalInertia Weil Generation ClassSet
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : LocalLevel t I → Type} [∀ U, AddCommGroup (B U)] [∀ U, Module k (B U)]
    {T : LocalTower t I k B} (C : ParabolicCenter t I k)

/-- Only the ramified case of Hamann--Lee, Assumption 4.35.
Here the character is the one giving the parameter by reciprocity.
The inverse convention is handled in the proof below. -/
def LocalTower.genericZero (T : LocalTower t I k B) (C : ParabolicCenter t I k) : Prop :=
  ∀ χ : Torus ℚ_[t] I →* kˣ, GenericRegular χ →
    semisimpleParameter (toralImage χ) → (Set.range (toralImage χ)).Finite →
    (∃ w : weil t, w.val.2 = 1 ∧ toralImage χ w ≠ 1) →
      T.zeroAt C (torusParameter χ)

variable {Γ X D : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D]
    {τ : Γ →* GroupAt ℚ_[t] I} [T2Space D] [LocallyCompactSpace D]
    [ContinuousConstSMul Γ D] [ContractibleSpace D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)]

set_option maxHeartbeats 1800000 in
theorem LocalTower.genericZero.correspondence (tk : (t:k) ≠ 0)
    (f : FiniteComparison (Copies.cohomology τ X D k) T.restriction)
    (v : T.genericZero C) :
    Correspondence.vanishing (fun j => PrincipalLevelSpectrum.of_parabolic j C) tk τ X D := by
  intro η gen reg fin
  have inv : GenericRegular η⁻¹ := by
    refine ⟨gen.1.inv,reg.smooth,?_,reg.generic⟩
    intro g hg eq
    exact gen.2.2.1 g hg fun a b e => inv_injective (eq a b e)
  have zero := v η⁻¹ inv reg.semisimple fin reg.ramified
  apply Eventually.frequently
  filter_upwards with j
  intro n hn eq
  exact f.convolution_zero (Copies.descent tk) C j _ zero n eq

end
end ACSP.Picard.Sim.Ball
