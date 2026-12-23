import ACSP.DihedralMatrixMorphisms

/-! # Reading a matrix on the elliptic axes -/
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

theorem row_entry (v : I → O) (j : I) :
    CurveMap.axis V.p V.prod j ≫ (V.row v).toMul = V.endo (v j) := by
  apply proper_ext
  intro z
  apply Additive.ofMul.injective
  rw [← Category.assoc,V.points]
  change Additive.ofMul (_ ≫ V.rowMap v) = _
  rw [V.row_eval,Finset.sum_eq_single j]
  · rw [coord,Category.assoc,axis_map,ite_eq_left rfl,Category.comp_id]
  · intro i _ hi
    rw [coord,Category.assoc,axis_map,ite_eq_right hi,comp_one,ofMul_one,smul_zero]
  simp

theorem matrix_entry (f : Matrix I I O) (i j : I) :
    CurveMap.axis V.p V.prod j ≫ V.matrix f ≫ V.p i = V.endo (f i j) := by
  rw [V.matrix_proj,V.row_entry]

theorem matrix_injective (inj : Function.Injective V.endo) : Function.Injective V.matrix := by
  intro f g h
  ext i j
  apply inj
  rw [← V.matrix_entry,← V.matrix_entry,h]

omit [IsAlgClosed k] in
theorem product_axes (z : pt ⟶ V.X) :
    ∏ i, (z ≫ V.p i) ≫ CurveMap.axis V.p V.prod i = z := by
  apply Fan.IsLimit.hom_ext V.prod
  intro j
  change onPoints (V.p j) (∏ i, (z ≫ V.p i) ≫ CurveMap.axis V.p V.prod i) = z ≫ V.p j
  rw [map_prod,Finset.prod_eq_single j]
  · change ((z ≫ V.p j) ≫ _) ≫ V.p j = _
    rw [Category.assoc,axis_map,ite_eq_left rfl,Category.comp_id]
  · intro i _ hi
    change ((z ≫ V.p i) ≫ _) ≫ V.p j = _
    rw [Category.assoc,axis_map,ite_eq_right (Ne.symm hi),comp_one]
  simp

end CurvePower
end
end ACSP.Arithmetic.Dihedral
