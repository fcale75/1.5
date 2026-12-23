import ACSP.DihedralSymmetricRows

/-! # Matrices and the homomorphisms of the power they define -/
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
open MonoidalCategory CartesianMonoidalCategory

theorem row_hom (v : I → O) : IsMonHom (V.row v).toMul := by
  suffices h : ∀ s : Finset I, IsMonHom (V.row (∑ i ∈ s, Pi.single i (v i))).toMul by
    simpa only [Finset.univ_sum_single] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero,toMul_zero,CategoryTheory.Hom.one_def]
    infer_instance
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add,toMul_add,V.single,CategoryTheory.Hom.mul_def]
    infer_instance

omit [DecidableEq I] in
theorem matrix_proj (f : Matrix I I O) (i : I) :
    V.matrix f ≫ V.p i = (V.row (f i)).toMul :=
  Fan.IsLimit.fac V.prod _ i

theorem matrix_hom (f : Matrix I I O) : IsMonHom (V.matrix f) := by
  have := V.row_hom
  constructor
  · rw [one_eq_one]
    apply Fan.IsLimit.hom_ext V.prod
    intro i
    change (_ ≫ V.matrix f) ≫ V.p i = _ ≫ V.p i
    rw [Category.assoc,V.matrix_proj,one_comp,one_comp]
  rw [mul_eq_mul,comp_mul]
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  change (_ ≫ V.matrix f) ≫ V.p i = _ ≫ V.p i
  rw [Category.assoc,V.matrix_proj,mul_comp,mul_comp]
  simp [Category.assoc,V.matrix_proj]

omit [DecidableEq I] in
theorem matrix_add (f g : Matrix I I O) :
    V.matrix (f + g) = V.matrix f * V.matrix g := by
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  change V.matrix (f+g) ≫ V.p i = (V.matrix f * V.matrix g) ≫ V.p i
  rw [V.matrix_proj,mul_comp,V.matrix_proj,V.matrix_proj]
  exact congrArg Additive.toMul (map_add V.row (f i) (g i))

omit [DecidableEq I] in
theorem matrix_zero : V.matrix 0 = 1 := by
  have e := V.matrix_add 0 0
  rw [zero_add] at e
  exact mul_left_cancel (e.symm.trans (_root_.mul_one _).symm)

omit [DecidableEq I] in
theorem matrix_neg (f : Matrix I I O) : V.matrix (-f) = (V.matrix f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← V.matrix_add,neg_add_cancel,V.matrix_zero]

omit [Fintype I] [IsAlgClosed k] in
theorem axis_hom (j : I) : IsMonHom (CurveMap.axis V.p V.prod j) := by
  let a := CurveMap.axis V.p V.prod j
  have h (i : I) : IsMonHom (a ≫ V.p i) := by
    unfold a
    rw [axis_map]
    split
    · infer_instance
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  change IsMonHom a
  constructor
  · rw [one_eq_one,one_eq_one]
    apply Fan.IsLimit.hom_ext V.prod
    intro i
    change (_ ≫ a) ≫ V.p i = _ ≫ V.p i
    rw [Category.assoc,one_comp,one_comp]
  rw [mul_eq_mul,mul_eq_mul,comp_mul]
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  change (_ ≫ a) ≫ V.p i = _ ≫ V.p i
  rw [Category.assoc,mul_comp,mul_comp,Category.assoc,Category.assoc]
  simp

end CurvePower
end
end ACSP.Arithmetic.Dihedral
