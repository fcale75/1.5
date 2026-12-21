import ACSP.SplitCosetMaps

/-! # Comparing ordinary cohomology of the double quotient with the principal tower -/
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

theorem pull_twice {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : H1 Z k) :
    pullback f k (pullback g k x) = pullback (g.comp f) k x := by
  obtain ⟨z,rfl⟩ := (Singular.boundary Z k).range.mkQ_surjective x
  rfl

theorem pull_identity {X : Type} [TopologicalSpace X] (x : H1 X k) :
    pullback (ContinuousMap.id X) k x = x := by
  obtain ⟨z,rfl⟩ := (Singular.boundary X k).range.mkQ_surjective x
  rfl

theorem left_inverse (q : ℕ) (x : H1 (Base τ (R ⧸ U) D q) k) :
    pullback (joinMap δ τ U act q) k (pullback (splitMap δ τ U act q) k x) = x := by
  rw [pull_twice,section_map,pull_identity]

theorem commute {n q : ℕ} (h : Admits n q a) (x : H1 (Base τ (R ⧸ U) D q) k) :
    pullback (splitMap δ τ U act n) k (pullback h.proj k x) =
    pullback (project (V := K n) (W := K q) (a := a) h) k (pullback (splitMap δ τ U act q) k x) := by
  rw [pull_twice,pull_twice,natural δ τ U act h]

def comparison (D k : Type) [TopologicalSpace D] [MulAction Γ D] [Field k] :
    FiniteComparison (Copies.cohomology τ (R ⧸ U) D k) (cohomology δ τ U D k).restriction where
  map q _ := pullback (splitMap δ τ U act q) k
  injective q _ := Function.LeftInverse.injective (left_inverse δ τ U act q)
  natural h _ _ := commute δ τ U act h

include act in
theorem compared [Fintype I] (P : SpectralData t I k) (van : (cohomology δ τ U D k).vanishes P) :
    Away.Quadratic.compared t (Copies.cohomology τ (R ⧸ U) D k) P :=
  (cohomology δ τ U D k).compared P (comparison δ τ U act D k) van

end DoubleCosets

end
end ACSP.Picard.Sim.Ball
