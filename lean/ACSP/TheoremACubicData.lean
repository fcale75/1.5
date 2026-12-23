import ACSP.HamiltonOddSignature
import ACSP.TheoremA

/-! # The arithmetic conclusion for a cubic with dual varieties -/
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
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]

variable [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem from_cubic_data (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D) (geometry : CubicData k) :
    occurrence H σ k ∧ infiniteModels H := by
  have hz : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  have fd : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨e⟩ := ham
  let B := (fix.model e).opposite
  have ha : B.a = -1 := rfl
  have hb : B.b = -1 := rfl
  obtain ⟨x,c,h⟩ := (H.signature_left σ).mp sig
  obtain ⟨S,h₁,h₂,inf⟩ := hamilton_odd_signature h hm.symm ha hb geometry
  refine ⟨⟨hz,fd,m,hm.symm,x,c,h,B,hamilton_positive_norm ha hb σ,S,h₁,h₂⟩,?_⟩
  intro R _ _ _ model
  exact AffineGroup.matrixModel.infinite model inf

end TheoremA
end
end ACSP.Arithmetic

