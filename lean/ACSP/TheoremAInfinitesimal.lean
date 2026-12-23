import ACSP.ThetaInfinitesimal
import ACSP.TheoremAFaithful

/-! # Theorem A with a first-order test in place of the perfect pairing -/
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


theorem from_first_order (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.EtaleInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (first : Inversion.thetaFirstOrder k₂) :
    occurrence H σ k₂ ∧ infiniteModels H := by
  let := residue_algebraic
  exact theoremA H sig size fix ham
    (cubic_of_separable_quotients (FreeAction.proved_separable_quotients k₂)
      (Polarization.etale_cubic laws model univ) (LineHom.picardGroupFunctor.varieties univ)
      (first.duality LineHom.picardGroupFunctor))

end TheoremA
end
end ACSP.Arithmetic
