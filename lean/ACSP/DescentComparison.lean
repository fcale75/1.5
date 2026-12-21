import ACSP.DescentBetti
import ACSP.SeparateDescent
import ACSP.PrimeDoubleQuotient

/-! # Natural finite-coefficient comparison for the double quotient -/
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

theorem join_natural {n q : ℕ} (h : Admits n q a) :
    (project (V := K n) (W := K q) (a := a) h).comp (joinMap (D := D) δ τ U act n) =
      (joinMap δ τ U act q).comp h.proj := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨y,g,d,rfl⟩ := Admits.every_base x
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective y
  rfl

theorem join_injective (q : ℕ) :
    Function.Injective (pullback (joinMap (D := D) δ τ U act q) k) := by
  apply Function.LeftInverse.injective (g := pullback (splitMap δ τ U act q) k)
  intro x
  rw [pull_twice,retract_map,pull_identity]

variable [ContractibleSpace D] [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ n, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U) D n)]
    [∀ n, IsCancelSMul Γ (Copies τ (R ⧸ U) D n)]

set_option maxHeartbeats 800000 in
def descentComparison (k : Type) [Field k] :
    FiniteComparison (cohomology δ τ U D k).restriction (descentTower δ τ U k).restriction where
  map q _ := (toProduct δ τ U act k q).comp
    ((Copies.descentEquiv (τ := τ) (X := R ⧸ U) (D := D) (k := k) q).symm.toLinearMap.comp
      (pullback (joinMap δ τ U act q) k))
  injective q _ := (toProduct_injective δ τ U act q).comp
    ((Copies.descentEquiv (τ := τ) (X := R ⧸ U) (D := D) (k := k) q).symm.injective.comp
      (join_injective δ τ U act q))
  natural := by
    intro n q a h _ _ x
    let e := Copies.descentEquiv (τ := τ) (X := R ⧸ U) (D := D) (k := k)
    change toProduct δ τ U act k n ((e n).symm (pullback (joinMap δ τ U act n) k
      (pullback (project (V := K n) (W := K q) (a := a) h) k x))) =
        (descentTower δ τ U k).restriction.pull h
          (toProduct δ τ U act k q ((e q).symm (pullback (joinMap δ τ U act q) k x)))
    rw [← toProduct_natural,pull_twice,join_natural,← pull_twice]
    congr 1
    apply (e n).injective
    rw [LinearEquiv.apply_symm_apply,← Copies.descent_natural,LinearEquiv.apply_symm_apply]

end DoubleCosets
end
end ACSP.Picard.Sim.Ball
