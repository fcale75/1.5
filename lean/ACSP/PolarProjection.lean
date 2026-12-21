import ACSP.ProductPolarMatrix
import ACSP.PicardCurvePower

/-! # The class of the origin on a single factor has one diagonal entry -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Hermitian.QuaternionModel.Hamilton Matrix
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech PicardSystem LocalFrameMap
open scoped Classical Quaternion
noncomputable section
variable {k A C D L : Type} [Field k] [CharP k 2]
    [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y] [GrpObj Z]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (P : PicardSystem Z.left A) (Q : PicardSystem Y.left D)
    (w : Omega k)
set_option maxHeartbeats 2200000


open OddCohomology

theorem polarMatrix.projection [DecidableEq L] (β : L → (E ⟶ Y)) (j : L)
    (p : Y ⟶ E) [IsMonHom p]
    (rel : ∀ i, β i ≫ p = if i = j then 𝟙 E else 1) :
    polarMatrix O Q w β (R.pullClass Q p.left O.base) (Matrix.single j j 1) := by
  have z : O.delta 0 = 0 := by
    rw [OriginClass.delta,ofAdd_zero,map_one,translate_one]
    rw [show R.pullClass R (Over.Hom.left (𝟙 E)) O.base = O.base from R.pull_id _,sub_self]
  have e₀ : curveEntry w (fun _ => 0) 0 :=
    ⟨1,one_ne_zero,0,by rw [map_zero,one_smul],fun x => by rw [map_zero]; rfl⟩
  have e₁ : curveEntry w id 1 :=
    ⟨1,one_ne_zero,1,by rw [map_one,one_smul],fun x => by rw [map_one,one_smul]; rfl⟩
  intro i l
  by_cases hi : i = j
  · subst i
    by_cases hl : l = j
    · subst l
      refine ⟨id,fun x => ?_,by simpa [Matrix.single_apply] using e₁⟩
      rw [axisDifference_pull,rel,ite_eq_left rfl,axisDifference,Category.comp_id]
      exact R.pull_id _
    refine ⟨fun _ => 0,fun x => ?_,by simpa [Matrix.single_apply,hl,Ne.symm hl] using e₀⟩
    rw [axisDifference_pull,rel,rel,ite_eq_left rfl,ite_eq_right hl,axisDifference,MonObj.comp_one,translate_one,
      show R.pullClass R (Over.Hom.left (𝟙 E)) O.base = O.base from R.pull_id _,sub_self,map_zero,z]
  refine ⟨fun _ => 0,fun x => ?_,by simpa [Matrix.single_apply,hi,Ne.symm hi] using e₀⟩
  rw [axisDifference_pull,rel,ite_eq_right hi,axisDifference,R.at_one,z]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
