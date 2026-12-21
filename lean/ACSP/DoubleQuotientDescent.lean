import ACSP.FiniteComparisonDescent
import ACSP.ProductBettiComparison
import ACSP.QuadraticBetti

/-! # Descent on the actual adelic double quotients -/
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


theorem right_inverse (q : ℕ) (x : H1 (Space δ τ U D (K q)) k) :
    pullback (splitMap δ τ U act q) k (pullback (joinMap δ τ U act q) k x) = x := by
  rw [pull_twice,retract_map,pull_identity]

include act in
theorem descent [Fintype I] (d : (Copies.cohomology τ (R ⧸ U) D k).Descent) :
    (cohomology δ τ U D k).restriction.Descent := by
  apply (comparison δ τ U act D k).descent d
  intro q x
  exact ⟨pullback (joinMap δ τ U act q) k x,right_inverse δ τ U act q x⟩

end DoubleCosets
end
end ACSP.Picard.Sim.Ball

namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H


variable [Fintype I] [Nonempty I] [Field k]

set_option maxHeartbeats 1200000 in
theorem double_quotient_descent {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (U : OpenSubgroup (awayGroup t A.val)) (cp : IsCompact (U : Set (awayGroup t A.val))) :
    (DoubleCosets.cohomology (diagonalAway t A.val)
      ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype) U.toSubgroup Y.D k).restriction.Descent := by
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  exact DoubleCosets.descent (diagonalAway t A.val)
    ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype) U.toSubgroup (fun _ _ => rfl)
    (principal_descent t (A := A) Y ctr bounds cov tk U cp)

end
end ACSP.Picard.Sim.Away.Quadratic
