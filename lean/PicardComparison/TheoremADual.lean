import AllLevels
import DualExistence

/-! # Theorem A with the dual constructed. The remaining geometric inputs
are the index theorem and the square formula for ample line bundles. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
open Kernel HamiltonSplit Inversion.ProjectivePair.Cech IntegralRows Principal
open scoped Quaternion Matrix Classical
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
set_option maxHeartbeats 5800000

namespace TheoremA
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W)

open IsLocalRing
local notation "O" => Hecke.integers (PadicAlgCl 2)
local notation "k₂" => ResidueField (O)
attribute [local instance] residualTwo residualClosed residualAlgebra

open CategoryTheory AlgebraicGeometry in
theorem all_levels_with_dual (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : ∀ (X : Over (Spec (CommRingCat.of k₂))) [GrpObj X] [IsProper X.hom]
      [AlgebraicGeometry.IsIntegral X.left], Polarization.HasAmple X → Polarization.AmpleLaws X)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  exact all_levels_with_poincare H sig size fix ham
    ⟨laws,PicardDual.hasDual_proved⟩ R matrix

end TheoremA
end
end ACSP.Arithmetic

#print axioms ACSP.Arithmetic.TheoremA.all_levels_with_dual
