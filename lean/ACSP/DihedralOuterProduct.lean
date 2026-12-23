import ACSP.DihedralPolarPull

/-! # Pulling back a degree one bundle by a row gives its Hermitian outer product -/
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

def outer (v : I → O) : Matrix I I O :=
  Matrix.of fun i j => star (v i) * v j

omit [DecidableEq I] in
theorem outer_proj (v : I → O) (z : pt ⟶ V.X) (i : I) :
    z ≫ V.matrix (outer v) ≫ V.p i = (z ≫ (V.row v).toMul) ≫ V.endo (star (v i)) := by
  apply Additive.ofMul.injective
  rw [V.matrix_proj,V.points]
  change Additive.ofMul (z ≫ V.rowMap _) = _ • Additive.ofMul (z ≫ V.rowMap v)
  rw [V.row_eval,V.row_eval,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_smul (star (v i)) (v j) (V.coord z j)

include faith sep rosati in
theorem mat_row (v : I → O) :
    F.mat (P.pullClass Q (V.row v).toMul.left a) = outer v := by
  have := V.row_hom
  apply F.determine faith sep
  intro z i
  rw [test_row,V.row_entry,rosati,outer_proj]

include faith sep S in
omit [StarRing O] in
theorem mat_translated_row (v : I → O) (t : pt ⟶ V.E) :
    F.mat (P.pullClass Q (V.row v).toMul.left (P.pullClass P (rightTranslate t).left a)) =
      F.mat (P.pullClass Q (V.row v).toMul.left a) := by
  have := V.row_hom
  apply F.determine faith sep
  intro z i
  rw [← F.entry,test_row,test_row,change_translate P S]

end Polarization
end CurvePower
end
end ACSP.Arithmetic.Dihedral
