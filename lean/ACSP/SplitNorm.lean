import ACSP.PlanePlace
import ACSP.RowTopology
import ACSP.MatrixRoots

/-!
# A complete norm for the split quaternion algebra

Transport the matrix norm through the splitting. Conjugation is
the adjugate and hence continuous in this topology.
-/
namespace ACSP.SplitUnitary
open Hermitian Hermitian.QuaternionModel Matrix Topology Sp
open scoped Matrix Matrix.Norms.Operator
noncomputable section

variable {P A : Type*} [NontriviallyNormedField P] [Ring A] [Algebra P A]
    (δ : A ≃ₐ[P] Two P)

@[instance_reducible] def matrixNorm : NormedRing A :=
  NormedRing.induced _ _ δ δ.injective

def matrixIsometry : letI := matrixNorm δ; A ≃ᵢ Two P :=
  letI := matrixNorm δ
  ⟨δ.toEquiv,AddMonoidHomClass.isometry_of_norm δ (fun _ => rfl)⟩

@[instance_reducible] def matrixAlgebra : letI := matrixNorm δ; NormedAlgebra P A :=
  letI := matrixNorm δ
  NormedAlgebra.induced P A (Two P) δ

theorem matrixComplete [CompleteSpace P] : letI := matrixNorm δ; CompleteSpace A := by
  let := matrixNorm δ
  have := FiniteDimensional.complete P (Two P)
  exact (matrixIsometry δ).completeSpace

variable [StarRing A] (adj : ∀ a, δ (star a) = adjugate (δ a))

include adj in
theorem matrixStar : letI := matrixNorm δ; ContinuousStar A := by
  let := matrixNorm δ
  have e : IsEmbedding δ := (matrixIsometry δ).isometry.isEmbedding
  constructor
  apply e.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,adj]
  exact e.continuous.matrix_adjugate

variable (B : QuaternionModel P A) (d : Fin 3 → Pˣ)

theorem standard_embedding : letI := matrixNorm δ
    IsEmbedding (fun g : GroupSp (Fin 3) P =>
      (((B.standardRows d δ adj).equiv g).val : (Fin 3 → A) → Fin 3 → A)) := by
  let := matrixNorm δ
  have c : Continuous δ := (matrixIsometry δ).continuous
  have ci : Continuous δ.symm := (matrixIsometry δ).symm.continuous
  exact model_embedding δ.toRingEquiv (Pi.basisFun A (Fin 3)) (gramMatrix d)
    (B.hermitian d) adj (B.split_gram d δ) c ci
    (by rw [Pi.basisFun_equivFun]; exact continuous_id) (by rw [Pi.basisFun_equivFun]; exact continuous_id)

end
end ACSP.SplitUnitary
