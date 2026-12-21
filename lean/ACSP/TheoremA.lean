import ACSP.HamiltonCanonicalLevel
import ACSP.RightQuaternionCoordinates
import ACSP.GenericFibreAction

/-! # Theorem A for right Hermitian spaces and all integral models

The remaining inputs concern only geometry over the coefficient field.
The construction of the level is uniform in the odd place and character.
The integer m in the statement is n − 2. -/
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

/-- One congruence level for all the odd places. The second assertion
allows the level to be taken inside any prescribed principal subgroup. -/
def occurrence (σ : F →+* ℝ) (k : Type) [Field k] [CharP k 2] : Prop :=
  ∃ (_ : CharZero Dᵐᵒᵖ) (_ : FiniteDimensional Dᵐᵒᵖ W) (m : ℕ)
    (dim : 3 + m = finrank Dᵐᵒᵖ W) (v : W) (a : F)
    (s : Signature H.left σ v a) (B : QuaternionModel F Dᵐᵒᵖ)
    (norm : B.NormTheorem) (S : Choices B (s.diagonal m)),
    let ρ := isometryDiagonal s norm dim
    IdealConclusion S (.inl 1) ρ k ∧ InEveryLattice S (.inl 1) ρ k

def infiniteModels : Prop :=
  ∀ (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R],
    AffineGroup.matrixModel R (definingAction H.left) →
    Infinite (Ab (AffineGroup.congruenceKernel R)) ∧ Infinite (AffineGroup.congruenceKernel R)

variable [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem theoremA (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D) (geometry : CubicTheorems k) :
    occurrence H σ k ∧ infiniteModels H := by
  have hz : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  have fd : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨e⟩ := ham
  let B := (fix.model e).opposite
  have ha : B.a = -1 := rfl
  have hb : B.b = -1 := rfl
  obtain ⟨x,c,h⟩ := (H.signature_left σ).mp sig
  obtain ⟨S,h₁,h₂,inf⟩ := hamilton_signature h hm.symm ha hb geometry
  refine ⟨⟨hz,fd,m,hm.symm,x,c,h,B,hamilton_positive_norm ha hb σ,S,h₁,h₂⟩,?_⟩
  intro R _ _ _ model
  exact AffineGroup.matrixModel.infinite model inf

end TheoremA
end
end ACSP.Arithmetic
