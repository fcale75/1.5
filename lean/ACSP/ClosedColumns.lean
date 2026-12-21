import ACSP.SplitTopology
import ACSP.SplitNorm

/-!
# Closedness of the split special unitary group

Reading the upper left entry of each quaternionic coefficient
recovers the original matrix of determinant one. The reading map is
continuous on all endomorphisms, so the inclusion is proper.
-/
namespace ACSP.SplitUnitary
open Matrix Module Topology Hermitian
open scoped Matrix Matrix.Norms.Operator
noncomputable section

theorem continuous_coordinates {D : Type*} [Ring D] [TopologicalSpace D]
    [IsTopologicalRing D] (b : Basis (Fin 3) D (Fin 3 → D)) :
    Continuous b.equivFun := by
  have e : ⇑b.equivFun = fun v => ∑ i, v i • b.equivFun (Pi.basisFun D (Fin 3) i) := by
    funext v
    simpa only [map_sum,map_smul] using congrArg b.equivFun (basis_expand v).symm
  rw [e]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

variable {P D : Type*} [NontriviallyNormedField P] [Ring D] [StarRing D] [Algebra P D]
  (δ : D ≃ₐ[P] Two P) {b : Basis (Fin 3) D (Fin 3 → D)} {G : GL (Fin 3) P}
  {H : Form D (Fin 3 → D)} (C : Coordinates H (diagonalEmbedding δ) b G)

theorem closed_columns : letI := matrixNorm δ
    IsClosedEmbedding (fun X => ((C.inclusion X).val : (Fin 3 → D) → Fin 3 → D)) := by
  let := matrixNorm δ
  have cd : Continuous (diagonalEmbedding δ) := by
    refine (matrixIsometry δ).symm.continuous.comp (f := diagonalHom P) ?_
    change Continuous (fun z : P × P => diagonalPair z.1 z.2)
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diagonalPair] <;> fun_prop
  let read := fun f : (Fin 3 → D) → Fin 3 → D =>
    Matrix.of fun i j => δ (b.equivFun (f (b j)) i) 0 0
  have cr : Continuous read := by
    apply continuous_matrix
    intro i j
    exact ((matrixIsometry δ).continuous.comp
      ((continuous_apply i).comp ((continuous_coordinates b).comp (continuous_apply (b j))))).matrix_elem 0 0
  let f := fun X => ((C.inclusion X).val : (Fin 3 → D) → Fin 3 → D)
  have eq : read ∘ f = Subtype.val := by
    funext X
    ext i j
    change δ (b.equivFun (Form.columnsMap (diagonalEmbedding δ) b (graph G X) (b j)) i) 0 0 =
      X.val i j
    rw [Form.coordinate,diagonalEmbedding_apply]
    rfl
  have hf : Continuous f := C.continuous_action cd
  have h : IsClosedEmbedding (read ∘ f) := by
    rw [eq]
    exact SpecialLinearGroup.isClosedEmbedding_val
  exact ⟨IsEmbedding.of_comp hf cr h.isEmbedding,
    (isProperMap_of_comp_of_t2 hf cr h.isProperMap).isClosedMap.isClosed_range⟩

end
end ACSP.SplitUnitary
