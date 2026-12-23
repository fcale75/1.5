import ACSP.AmpleCubicData
import ACSP.HamiltonProjectiveSignature
import ACSP.TheoremACubicData
import ACSP.TheoremAAllLevels

/-! # Theorem A using the Riemann–Roch formula only for ample bundles -/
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


theorem from_polarized_data (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (geometry : PolarizedData k₂) : occurrence H σ k₂ ∧ infiniteModels H := by
  let := residue_algebraic
  have hz : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  have fd : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨e⟩ := ham
  let B := (fix.model e).opposite
  have ha : B.a = -1 := rfl
  have hb : B.b = -1 := rfl
  obtain ⟨x,c,h⟩ := (H.signature_left σ).mp sig
  obtain ⟨S,h₁,h₂,inf⟩ := hamilton_projective_signature h hm.symm ha hb geometry
  refine ⟨⟨hz,fd,m,hm.symm,x,c,h,B,hamilton_positive_norm ha hb σ,S,h₁,h₂⟩,?_⟩
  intro R _ _ _ model
  exact AffineGroup.matrixModel.infinite model inf

theorem from_ample_rr (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.AmpleInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) :
    occurrence H σ k₂ ∧ infiniteModels H := by
  let := residue_algebraic
  have geometry : PolarizedData k₂ :=
    ⟨ample_cubic laws model univ,
      (FreeAction.proved_separable_quotients k₂).affine,
      LineHom.picardGroupFunctor.varieties univ,laws.dual⟩
  exact from_polarized_data H sig size fix ham geometry

variable (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]

theorem all_levels_of_ample_rr (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.AmpleInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂)
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧
    Infinite (Ab (AffineGroup.congruenceKernel R)) ∧ Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,_⟩ := from_ample_rr H sig size fix ham laws model univ
  obtain ⟨h,inf⟩ := occurrence.at_faithful H R matrix occ
  exact ⟨h.classical H R,inf⟩

end TheoremA
end
end ACSP.Arithmetic
