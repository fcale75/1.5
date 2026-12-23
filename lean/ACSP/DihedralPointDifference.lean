import ACSP.DihedralGeometricCube
import ACSP.DihedralPermutationIndex

/-! # Change of a line bundle under translation by a rational point -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {C : Type} [AddCommGroup C] (Q : PicardSystem X.left C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def changeAt (x : pt ⟶ X) : C →+ C :=
  Q.pullClass Q (rightTranslate x).left - AddMonoidHom.id C

theorem change_value (x : pt ⟶ X) (a : C) :
    changeAt Q x a = Q.pullClass Q (rightTranslate x).left a - a := rfl

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [GeometricallyIntegral X.hom] (S : PicardProducts X)
attribute [local instance] PicardProducts.a PicardProducts.c

include S in
theorem change_mul (a : C) (x y : pt ⟶ X) :
    changeAt Q (x*y) a = changeAt Q x a + changeAt Q y a :=
  Q.translates_add S.double S.triple (S.universal.geometric_faces Q S.double S.triple) a x y

include S in
theorem change_power (a : C) (x : pt ⟶ X) (n : ℕ) :
    changeAt Q (x^n) a = n • changeAt Q x a := by
  induction n with
  | zero =>
    have e := change_mul Q S a 1 1
    rw [_root_.one_mul] at e
    rw [pow_zero,zero_smul]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | succ n h =>
    rw [pow_succ,change_mul Q S,h,add_nsmul,one_nsmul]

include S in
theorem change_translate (a : C) (x y : pt ⟶ X) :
    changeAt Q y (Q.pullClass Q (rightTranslate x).left a) = changeAt Q y a := by
  have e := change_mul Q S a y x
  simp only [change_value] at e ⊢
  rw [translate_mul,Over.comp_left,Q.pull_comp Q Q] at e
  rw [sub_eq_iff_eq_add.mp e]
  abel

end
end ACSP.Arithmetic.Dihedral
