import ACSP.TheoremAExplicitCubic
import ACSP.ClassicalPolarization

/-! # Theorem A from Picard representability, duality, cohomology and theta perfection -/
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

theorem from_classical_geometry (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.ClassicalInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂) :
    occurrence H σ k₂ ∧ reducedOccurrence H σ ∧ infiniteModels H := by
  exact from_explicit_cubic H sig size fix ham (laws.inputs univ) model univ perfect

theorem integral_from_classical_geometry (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.ClassicalInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.matrixModel R (definingAction H.left)) :
    atIntegralModel H R σ k₂ ∧ Infinite (Kernel.Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,_,inf⟩ := from_classical_geometry H sig size fix ham laws model univ perfect
  exact ⟨occurrence.integral H R matrix occ,inf R matrix⟩

end TheoremA
end
end ACSP.Arithmetic

