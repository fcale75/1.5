import ACSP.DescentComparison

/-! # The comparison with descent classes is onto at neat principal levels -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

open Singular
namespace DoubleCosets
variable {Γ R D : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {V W L : LocalLevel t I} {a b c : GroupAt ℚ_[t] I}
variable (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R) [Finite I]
local notation "K" => LocalLevel.principal t I
variable [MulAction Γ (R ⧸ U)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U) =
    QuotientGroup.mk (δ γ * r))


open DescentClasses
include act

theorem toProduct_surjective (q : ℕ) : Function.Surjective (toProduct δ τ U act k q) := by
  apply Function.RightInverse.surjective
    (g := DescentClasses.pull (joinLabel δ τ U q) k (join_act δ τ U act q))
  intro x
  obtain ⟨z,rfl⟩ := onto x
  unfold toProduct
  rw [pull_cls,pull_cls]
  congr 1
  apply Subtype.ext
  funext γ w
  obtain ⟨r,g,rfl⟩ := label_rep w
  rfl

theorem join_surjective (q : ℕ) :
    Function.Surjective (pullback (joinMap (D := D) δ τ U act q) k) := by
  apply Function.RightInverse.surjective (g := pullback (splitMap δ τ U act q) k)
  intro x
  rw [pull_twice,section_map,pull_identity]

variable [ContractibleSpace D] [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ n, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U) D n)]
    [∀ n, IsCancelSMul Γ (Copies τ (R ⧸ U) D n)]


theorem descentComparison_bijective (q : ℕ) (neat : NeatProLevel (fullLevel t I q)) :
    Function.Bijective ((descentComparison (D := D) δ τ U act k).map q neat) := by
  refine ⟨(descentComparison (D := D) δ τ U act k).injective q neat,?_⟩
  exact (toProduct_surjective δ τ U act q).comp
    ((Copies.descentEquiv (τ := τ) (X := R ⧸ U) (D := D) (k := k) q).symm.surjective.comp
      (join_surjective δ τ U act q))

end DoubleCosets
end
end ACSP.Picard.Sim.Ball
