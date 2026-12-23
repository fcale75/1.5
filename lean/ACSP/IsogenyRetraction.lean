import ACSP.AbelianDualDegrees
import ACSP.ProperRigidityOpen

/-! # A split isogeny is an isomorphism

The difference between the identity and the projection factors through
a finite scheme. It is constant, and its value at the identity is trivial.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
open ACSP.Arithmetic.HamiltonSplit PicardSystem
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] {D : AbelianInvariants k}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem IsogenyDegrees.retraction (law : IsogenyDegrees D) (dim : D.dim X = D.dim Y)
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y) :
    p ≫ i = 𝟙 X := by
  have prod := law.comp dim.symm dim i inferInstance p inferInstance
  rw [split,law.id] at prod
  have nz : D.degree p ≠ 0 := by
    intro h
    rw [h,mul_zero] at prod
    exact one_ne_zero prod
  let K := equalizer p (1 : X ⟶ Y)
  have : IsFinite K.hom := (law.length X Y dim p inferInstance nz).1
  have : IsAffine K.left := isAffine_of_isAffineHom K.hom
  let d := (𝟙 X) / (p ≫ i)
  have killed : d ≫ p = d ≫ (1 : X ⟶ Y) := by
    unfold d
    rw [GrpObj.div_comp,Category.id_comp,Category.assoc,split,Category.comp_id,div_self',comp_one]
  let f : X ⟶ K := equalizer.lift d killed
  apply proper_ext
  intro x
  have c := Rigidity.constant_in_affine f x 1 (𝟙 K.left) (by
    rintro z _
    exact ⟨z,rfl⟩)
  have h := congrArg (fun a => a ≫ equalizer.ι p (1 : X ⟶ Y)) c
  change (x ≫ f) ≫ _ = ((1 : pt ⟶ X) ≫ f) ≫ _ at h
  rw [Category.assoc,Category.assoc,show f ≫ _ = d from equalizer.lift_ι _ _] at h
  unfold d at h
  rw [GrpObj.comp_div,GrpObj.comp_div,Category.comp_id,Category.comp_id,one_comp,
    div_self',div_eq_one] at h
  exact h.symm.trans (Category.comp_id x).symm

end
end ACSP.Inversion.ProjectivePair.Cech
