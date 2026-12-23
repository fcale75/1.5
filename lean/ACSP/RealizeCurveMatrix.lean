import ACSP.CurveMatrixComposition

/-! # Matrices as actual morphisms of the elliptic power -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k I J : Type} [Field k] [CharP k 2]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
set_option maxHeartbeats 2600000
variable [IsAlgClosed k] [IsProper P.hom] [IsReduced P.left]
    (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p)) (e : J ≃ I)

def realizeMatrix (r : Matrix I I (curveEnd c)) : P ⟶ P :=
  (matrix_morphism p prod (r.submatrix e e)).choose

scoped instance realizeMatrix_hom (r : Matrix I I (curveEnd c)) :
    IsMonHom (realizeMatrix c p prod e r) :=
  (matrix_morphism p prod (r.submatrix e e)).choose_spec.choose

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem realizeMatrix_apply (r : Matrix I I (curveEnd c)) (x : J → Points k) :
    labels c p prod (.ofAdd x) ≫ realizeMatrix c p prod e r =
      labels c p prod (.ofAdd (matrixOnPoints (r.submatrix e e) x)) := by
  rw [endAction_apply]
  have h : endAction c p prod (realizeMatrix c p prod e r) = matrixOnPoints (r.submatrix e e) :=
    (matrix_morphism p prod (r.submatrix e e)).choose_spec.choose_spec
  rw [h]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem realizeMatrix_unique (r : Matrix I I (curveEnd c)) (f : P ⟶ P) [IsMonHom f]
    (h : endAction c p prod f = matrixOnPoints (r.submatrix e e)) :
    f = realizeMatrix c p prod e r := by
  apply proper_ext
  intro z
  obtain ⟨x,rfl⟩ := (labels c p prod).surjective z
  change labels c p prod (.ofAdd x.toAdd) ≫ f = labels c p prod (.ofAdd x.toAdd) ≫ _
  rw [endAction_apply,h,realizeMatrix_apply]

omit [Fintype I] in
theorem realizeMatrix_one : realizeMatrix c p prod e 1 = 𝟙 P := by
  apply proper_ext
  intro z
  obtain ⟨x,rfl⟩ := (labels c p prod).surjective z
  change labels c p prod (.ofAdd x.toAdd) ≫ _ = _
  rw [realizeMatrix_apply,Matrix.submatrix_one_equiv,matrix_identity,Category.comp_id]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem realizeMatrix_mul (r s : Matrix I I (curveEnd c)) :
    realizeMatrix c p prod e (r*s) =
      realizeMatrix c p prod e s ≫ realizeMatrix c p prod e r := by
  apply proper_ext
  intro z
  obtain ⟨x,rfl⟩ := (labels c p prod).surjective z
  change labels c p prod (.ofAdd x.toAdd) ≫ _ = labels c p prod (.ofAdd x.toAdd) ≫ _
  rw [realizeMatrix_apply,← Category.assoc,realizeMatrix_apply,realizeMatrix_apply,
    ← Matrix.submatrix_mul_equiv r s e e e,matrix_comp]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
