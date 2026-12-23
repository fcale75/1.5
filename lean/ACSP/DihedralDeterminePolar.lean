import ACSP.DihedralPolarization

/-! # The tests on the axes determine the matrix and prove additivity -/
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

include faith sep in
theorem determine (b : C) (g : Matrix I I O)
    (h : ∀ (z : pt ⟶ V.X) (i : I),
      axisTest V.p V.prod P Q i z b = changeAt P (z ≫ V.matrix g ≫ V.p i) a) :
    F.mat b = g := by
  apply V.matrix_injective faith
  apply proper_ext
  intro z
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  change (z ≫ V.matrix (F.mat b)) ≫ V.p i = (z ≫ V.matrix g) ≫ V.p i
  rw [Category.assoc,Category.assoc]
  exact sep (sub_left_inj.mp ((F.entry b z i).symm.trans (h z i)))

include faith sep S in
theorem mat_add (b c : C) : F.mat (b+c) = F.mat b + F.mat c := by
  apply F.determine faith sep
  intro z i
  rw [map_add,F.entry,F.entry,V.matrix_add,mul_comp,comp_mul,change_mul P S]

def additive (faith : Function.Injective V.endo)
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)
    (S : PicardProducts V.E) : C →+ Matrix I I O :=
  AddMonoidHom.mk' F.mat (F.mat_add faith sep S)

end Polarization
end CurvePower
end
end ACSP.Arithmetic.Dihedral
