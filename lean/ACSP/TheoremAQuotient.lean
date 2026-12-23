import ACSP.TheoremAWeilReduction
import ACSP.FreeQuotientExistence

/-! # Theorem A with the finite subgroup quotients constructed -/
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

theorem with_constructed_quotients (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k₂) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants)
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin invariants)
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂) :
    occurrence H σ k₂ ∧ reducedOccurrence H σ ∧ infiniteModels H := by
  exact with_integral_weil H sig size fix ham invariants laws
    model origin (FreeAction.proved_separable_quotients k₂) univ perfect

end TheoremA
end
end ACSP.Arithmetic

