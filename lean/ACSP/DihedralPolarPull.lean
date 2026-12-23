import ACSP.DihedralProductAdjoint

/-! # The polarization of the pullback is given by conjugate transpose on the left -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
open scoped Matrix.Module
namespace CurvePower
variable {O I : Type} [Ring O] [Fintype I] [DecidableEq I]
    [IsAlgClosed k] (V : CurvePower k O I)
attribute [local instance] commutative
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (P : PicardSystem V.E.left A) (Q : PicardSystem V.X.left C) (a : A)
namespace Polarization
variable {V P Q a} (F : V.Polarization P Q a)
    (faith : Function.Injective V.endo)
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)
    (S : PicardProducts V.E)
variable [StarRing O] (rosati : ∀ (b : O) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V.E),
    P.pullClass P (V.endo b).left (changeAt P x a) = changeAt P (x ≫ V.endo (star b)) a)
open Matrix

include faith sep rosati S in
theorem mat_pull (g : Matrix I I O) (b : C) :
    F.mat (Q.pullClass Q (V.matrix g).left b) = gᴴ * F.mat b * g := by
  have := V.matrix_hom
  apply F.determine faith sep
  intro z i
  rw [axisTest,AddMonoidHom.comp_apply,pull_change,F.spec,← Q.pull_comp Q P,
    ← Over.comp_left,V.adjoint_on_axis P Q a S rosati,V.matrix_times,V.matrix_times]
  simp only [Category.assoc]

omit [StarRing O] [DecidableEq I] in
theorem negate (T : PicardProducts V.X) (b : C) (h : F.mat b = 0) :
    Q.pullClass Q (inverseMap V.X) b = -b := by
  let := T.c
  apply T.universal.negate Q T.double
  intro z
  apply sub_eq_zero.mp
  have e := F.spec b z
  rw [h,V.matrix_zero,MonObj.comp_one,change_value,change_value,translate_one,
    Over.id_left,Q.pull_id,sub_self] at e
  exact e

end Polarization
end CurvePower
end
end ACSP.Arithmetic.Dihedral
