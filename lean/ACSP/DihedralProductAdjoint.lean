import ACSP.DihedralRowDifference

/-! # The adjoint of a matrix for the principal product polarization -/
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
variable (S : PicardProducts V.E)
variable [StarRing O] (rosati : ∀ (b : O) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V.E),
    P.pullClass P (V.endo b).left (changeAt P x a) = changeAt P (x ≫ V.endo (star b)) a)
open Matrix

include rosati S in
theorem adjoint_on_axis (g : Matrix I I O) (z : pt ⟶ V.X) (i : I) :
    Q.pullClass P (CurveMap.axis V.p V.prod i ≫ V.matrix g).left
      (changeAt Q z (principalClass V.p P Q a)) =
    changeAt P (z ≫ V.matrix gᴴ ≫ V.p i) a := by
  rw [principalClass,map_sum,map_sum,V.matrix_proj,V.row_change P a S]
  apply Finset.sum_congr rfl
  intro j _
  rw [pull_change,← P.pull_comp Q P,← Over.comp_left,Category.assoc,V.matrix_entry,
    rosati,conjTranspose_apply]

end CurvePower
end
end ACSP.Arithmetic.Dihedral
