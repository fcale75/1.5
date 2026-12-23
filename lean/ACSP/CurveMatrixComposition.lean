import ACSP.GeometricIndex

/-! # Composition and the action of integral diagonal matrices on a power -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k I J : Type} [Field k]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
set_option maxHeartbeats 2600000

def pointEval (x : Points k) : curveEnd c →+ Points k :=
  AddMonoidHom.mk' (fun a => a.val x) (by intros; rfl)

variable {c}

omit [DecidableEq J] in
theorem matrix_comp (M N : Matrix J J (curveEnd c)) (x : J → Points k) :
    matrixOnPoints (M * N) x = matrixOnPoints M (matrixOnPoints N x) := by
  funext i
  change ∑ j, pointEval c (x j) ((M * N) i j) =
    ∑ l, (M i l).val (∑ j, (N l j).val (x j))
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  rfl

theorem matrix_identity (x : J → Points k) :
    matrixOnPoints (c := c) 1 x = x := by
  funext i
  change ∑ j, ((1 : Matrix J J (curveEnd c)) i j).val (x j) = _
  rw [Finset.sum_eq_single i,Matrix.one_apply_eq]
  · rfl
  · intro j _ ne
    rw [Matrix.one_apply_ne ne.symm]
    rfl
  simp

omit [DecidableEq J] in
theorem matrix_integer_diag (d : I → ℤ) (e : J ≃ I) (x : J → Points k) (j : J) :
    matrixOnPoints ((integerEnd c I (Matrix.diagonal d)).submatrix e e) x j =
      (d (e j)) • x j := by
  change ∑ l, pointEval c (x l) (Int.castRingHom (curveEnd c)
    (Matrix.diagonal d (e j) (e l))) = _
  rw [Finset.sum_eq_single j,Matrix.diagonal_apply_eq]
  · change pointEval c (x j) ((d (e j) : ℤ) : curveEnd c) = _
    rw [← zsmul_one,map_zsmul]
    rfl
  · intro i _ ne
    rw [Matrix.diagonal_apply_ne d (e.injective.ne ne.symm),map_zero,map_zero]
  simp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
