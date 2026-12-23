import TheoremA
import TheoremALifts
import Poincare

/-! # Theorem A with the curve, universal family, and local Weil lifts constructed
The remaining geometric input is AmpleInputs (ample Riemann–Roch, the index
theorem, and the closed dual). -/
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

theorem all_levels_with_poincare (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.AmpleInputs k₂)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨model,inf⟩ := with_weierstrass_all_levels H sig size fix ham laws
    (poincare_proved k₂) R matrix
  exact ⟨model,classicalIntegralModel.realized H R model,inf⟩

end TheoremA
end
end ACSP.Arithmetic

#print axioms ACSP.Arithmetic.TheoremA.all_levels_with_poincare
