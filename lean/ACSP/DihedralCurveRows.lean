import ACSP.DihedralCurvePower

/-! # Evaluation determines the row maps and their compositions -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k O I : Type} [Field k] [Ring O] [Fintype I] [DecidableEq I]
open scoped Matrix.Module
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurvePower
variable [IsAlgClosed k] (V : CurvePower k O I)

def row : (I → O) →+ Additive (V.X ⟶ V.E) :=
  AddMonoidHom.mk' (fun v => .ofMul (V.rowMap v)) (by
    intro v w
    apply Additive.toMul.injective
    apply proper_ext
    intro x
    change x ≫ V.rowMap (v+w) = x ≫ (V.rowMap v * V.rowMap w)
    rw [comp_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,V.row_eval,Pi.add_apply,add_smul,Finset.sum_add_distrib])

theorem single (i : I) (b : O) :
    (V.row (Pi.single i b)).toMul = V.p i ≫ V.endo b := by
  apply proper_ext
  intro x
  apply Additive.ofMul.injective
  change Additive.ofMul (x ≫ V.rowMap _) = _
  rw [V.row_eval,← Category.assoc,V.points,Finset.sum_eq_single i,Pi.single_eq_same]
  · rfl
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · simp

theorem axis (i : I) : (V.row (Pi.single i 1)).toMul = V.p i := by
  rw [V.single]
  apply proper_ext
  intro x
  apply Additive.ofMul.injective
  rw [← Category.assoc,V.points,one_smul]

def matrix (f : Matrix I I O) : V.X ⟶ V.X :=
  Fan.IsLimit.lift V.prod (fun i => (V.row (f i)).toMul)

theorem matrix_coord (f : Matrix I I O) (x : pt ⟶ V.X) :
    V.coord (x ≫ V.matrix f) = f • V.coord x := by
  funext i
  rw [Matrix.Module.smul_apply,← V.row_eval]
  change Additive.ofMul ((x ≫ V.matrix f) ≫ V.p i) = _
  have e : V.matrix f ≫ V.p i = V.rowMap (f i) := Fan.IsLimit.fac V.prod _ i
  rw [Category.assoc,e]

theorem matrix_one : V.matrix 1 = 𝟙 V.X := by
  apply proper_ext
  intro x
  apply V.coord_injective
  rw [V.matrix_coord,one_smul,Category.comp_id]

theorem matrix_times (f g : Matrix I I O) :
    V.matrix (g*f) = V.matrix f ≫ V.matrix g := by
  apply proper_ext
  intro x
  apply V.coord_injective
  rw [← Category.assoc,V.matrix_coord,V.matrix_coord,V.matrix_coord,mul_smul]

theorem matrix_fixed (f : Matrix I I O) :
    (1 : pt ⟶ V.X) ≫ V.matrix f = 1 := by
  apply V.coord_injective
  have e : V.coord 1 = 0 := by
    funext i
    rw [coord,one_comp,ofMul_one]
    rfl
  rw [V.matrix_coord,e,smul_zero]

end CurvePower
end
end ACSP.Arithmetic.Dihedral
