import ACSP.EulerCubic
import ACSP.TheoremACubicData
import ACSP.TheoremAAllLevels

/-! # Theorem A with Euler characteristic scaling and first-order detection proved -/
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


theorem from_picard_cohomology (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.PicardIndexInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) :
    occurrence H σ k₂ ∧ infiniteModels H := by
  let := residue_algebraic
  exact from_cubic_data H sig size fix ham
    ⟨cubic_of_geometry (Polarization.picard_cubic laws model univ),
      (FreeAction.proved_separable_quotients k₂).affine,
      LineHom.picardGroupFunctor.varieties univ,laws.dual⟩

variable (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]

theorem all_levels_of_picard_cohomology (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.PicardIndexInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂)
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧
    Infinite (Ab (AffineGroup.congruenceKernel R)) ∧ Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,_⟩ := from_picard_cohomology H sig size fix ham laws model univ
  obtain ⟨h,inf⟩ := occurrence.at_faithful H R matrix occ
  exact ⟨h.classical H R,inf⟩

end TheoremA
end
end ACSP.Arithmetic


