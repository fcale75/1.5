import ACSP.RealizeCurveMatrix

/-! # The degree on matrices obtained from the geometric degree on a power -/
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

omit [DecidableEq J] in
theorem realizeMatrix_diagonal [IsProper E.hom] (d : I → ℤ) (j : J) :
    realizeMatrix c p prod e (integerEnd c I (Matrix.diagonal d)) ≫ p j =
      p j ^ (d (e j)) := by
  apply proper_ext
  intro z
  obtain ⟨x,rfl⟩ := (labels c p prod).surjective z
  change labels c p prod (.ofAdd x.toAdd) ≫ _ = labels c p prod (.ofAdd x.toAdd) ≫ _
  rw [← Category.assoc,realizeMatrix_apply,GrpObj.comp_zpow]
  change tuple c p prod _ ≫ p j = (tuple c p prod _ ≫ p j) ^ _
  rw [coordinate,coordinate]
  change c (.ofAdd (matrixOnPoints ((integerEnd c I (Matrix.diagonal d)).submatrix e e)
    x.toAdd j)) = c (.ofAdd (x.toAdd j)) ^ _
  rw [matrix_integer_diag,ofAdd_zsmul,map_zpow]

structure PowerDegree (p : J → (P ⟶ E)) where
  deg : (P ⟶ P) → ℕ
  id : deg (𝟙 P) = 1
  composite : ∀ (f g : P ⟶ P) [IsMonHom f] [IsMonHom g], deg (f ≫ g) = deg f * deg g
  diagonal : ∀ (d : J → ℤ) (f : P ⟶ P) [IsMonHom f], (∀ j, f ≫ p j = p j ^ d j) →
    (deg f : ℤ) = ∏ j, (d j)^2

def degreeOnMatrices (D : PowerDegree p) : Matrix I I (curveEnd c) →* ℕ where
  toFun r := D.deg (realizeMatrix c p prod e r)
  map_one' := by rw [realizeMatrix_one,D.id]
  map_mul' r s := by rw [realizeMatrix_mul,D.composite,mul_comm]

theorem degreeOnMatrices_diagonal [IsProper E.hom] (D : PowerDegree p) (d : I → ℤ) :
    (degreeOnMatrices c p prod e D (integerEnd c I (Matrix.diagonal d)) : ℤ) =
      ∏ i, (d i)^2 :=
  (D.diagonal (fun j => d (e j)) _ (realizeMatrix_diagonal c p prod e d)).trans
    (Equiv.prod_comp e (fun i => (d i)^2))

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
