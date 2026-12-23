import ACSP.CurveMatrixComposition

/-! # Recovering an endomorphism from its restrictions to the elliptic axes -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k I J : Type} [Field k]
    [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
set_option maxHeartbeats 2600000
variable 
    (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p)) (e : J ≃ I)

def axisEnd (f : P ⟶ P) [IsMonHom f] (i j : J) : curveEnd c := by
  let a := endAction c p prod f
  let b : AddMonoid.End (Points k) :=
    AddMonoidHom.mk' (fun x => a (Pi.single j x) i) (by
      intro x y
      rw [Pi.single_add,map_add]
      rfl)
  refine ⟨b,axis p prod j ≫ f ≫ p i,?_⟩
  intro x
  rw [← Category.assoc,on_axis,← Category.assoc,endAction_apply]
  exact coordinate c p prod _ i

def axisMatrix (f : P ⟶ P) [IsMonHom f] : Matrix I I (curveEnd c) :=
  Matrix.of fun i j => axisEnd c p prod f (e.symm i) (e.symm j)

theorem axisMatrix_apply (f : P ⟶ P) [IsMonHom f] (i j : I) (x : Points k) :
    (axisMatrix c p prod e f i j).val x =
      endAction c p prod f (Pi.single (e.symm j) x) (e.symm i) := rfl

variable [Fintype J]

theorem axisMatrix_action (f : P ⟶ P) [IsMonHom f] :
    endAction c p prod f = matrixOnPoints ((axisMatrix c p prod e f).submatrix e e) := by
  apply AddMonoidHom.ext
  intro x
  have h : ∑ j, Pi.single j (x j) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
    · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
    simp
  rw [← h,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  funext i
  rw [matrix_single,Matrix.submatrix_apply,axisMatrix_apply,e.symm_apply_apply,e.symm_apply_apply]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
