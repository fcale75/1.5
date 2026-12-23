import ACSP.IntrinsicPolarization
import ACSP.TheoremALineGeometry

/-! # Theorem A with ampleness and principal polarization defined intrinsically -/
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

theorem from_duality_and_cohomology (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.Inputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂) :
    occurrence H σ k₂ ∧ reducedOccurrence H σ ∧ infiniteModels H := by
  exact from_line_geometry H sig size fix ham (Polarization.predicates k₂) laws.geometry
    model origin univ perfect

end TheoremA
end
end ACSP.Arithmetic

