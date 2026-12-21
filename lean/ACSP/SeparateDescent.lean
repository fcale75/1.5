import ACSP.DescentTower
import ACSP.ProductBettiComparison

/-! # Separating the two finite cosets in descent data -/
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
theorem separate_act (q : ℕ) (γ : Γ) (z : Label δ τ U (K q)) :
    separate δ τ U q (γ • z) = γ • separate δ τ U q z := by
  obtain ⟨r,g,rfl⟩ := label_rep z
  change Labels.atPoint τ q (QuotientGroup.mk (δ γ*r) : R ⧸ U) (τ γ*g) =
    Labels.atPoint τ q (γ • (QuotientGroup.mk r : R ⧸ U)) (τ γ*g)
  rw [act]

theorem join_act (q : ℕ) (γ : Γ) (z : Labels τ (R ⧸ U) q) :
    joinLabel δ τ U q (γ • z) = γ • joinLabel δ τ U q z := by
  obtain ⟨x,g,rfl⟩ := Labels.every z
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective x
  change joinLabel δ τ U q (Labels.atPoint τ q (γ • (QuotientGroup.mk r : R ⧸ U)) (τ γ*g)) =
    label δ τ U (K q) (δ γ*r) (τ γ*g)
  rw [act]
  rfl

def toProduct (k : Type) [Field k] (q : ℕ) :=
  DescentClasses.pull (separate δ τ U q) k (separate_act δ τ U act q)

theorem toProduct_injective (q : ℕ) : Function.Injective (toProduct δ τ U act k q) := by
  apply Function.LeftInverse.injective
    (g := DescentClasses.pull (joinLabel δ τ U q) k (join_act δ τ U act q))
  intro x
  obtain ⟨z,rfl⟩ := onto x
  unfold toProduct
  rw [pull_cls,pull_cls]
  congr 1
  apply Subtype.ext
  funext γ w
  obtain ⟨y,g,rfl⟩ := Labels.every w
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective y
  rfl

theorem toProduct_natural {n q : ℕ} (h : Admits n q a)
    (x : DescentClasses Γ (Labels τ (R ⧸ U) q) k) :
    toProduct δ τ U act k n (DescentClasses.pull h.move k h.equivariant x) =
    (descentTower δ τ U k).restriction.pull h (toProduct δ τ U act k q x) := by
  obtain ⟨z,rfl⟩ := onto x
  unfold toProduct
  change _ = DescentClasses.pull (move (δ := δ) (τ := τ) (U := U) (V := K n) (W := K q) (a := a) h) k (move_act _) (DescentClasses.pull (separate δ τ U q) k (separate_act δ τ U act q) (cls Γ _ k z))
  rw [pull_cls,pull_cls,pull_cls,pull_cls]
  congr 1
  apply Subtype.ext
  funext γ w
  obtain ⟨r,g,rfl⟩ := label_rep w
  rfl

end DoubleCosets
end
end ACSP.Picard.Sim.Ball
