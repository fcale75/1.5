import ACSP.DihedralSurfaceInclusion

/-! # Restriction of the two inverse integral matrices as scheme morphisms -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurvePower
open CurveSquare
variable {O : Type} [Ring O] {m : ℕ} (V : CurvePower k O (Fin 3 ⊕ Fin m))
local notation "p₁" => (prod.fst : V.E ⨯ V.E ⟶ V.E)
local notation "p₂" => (prod.snd : V.E ⨯ V.E ⟶ V.E)
variable {D W : Type} [DivisionRing D] [StarRing D] [CharZero Dᵐᵒᵖ]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] {H : Form Dᵐᵒᵖ W} {P : H.UnitPair}
    [StarRing O] (F : P.Frame m) (incl : OrderEmbedding O D) [IsAlgClosed k]
open scoped Matrix.Module

theorem surface_reflect :
    V.surface ≫ V.matrix (F.integralRep incl (F.reflection incl)⁻¹) =
      reflect V.E ≫ V.surface := by
  have := CurveSquare.proper V.E
  have := CurveSquare.integral V.E
  apply proper_ext
  intro x
  apply V.coord_injective
  rw [← Category.assoc,← Category.assoc,V.matrix_coord,V.surface_coord,V.surface_coord,
    ← F.product_action]
  rw [F.reflect_rows incl (T := Additive (pt ⟶ V.E))]
  simp only [integerRow,one_smul,zero_smul,zero_add,add_zero,neg_smul,Category.assoc,
    CurveSquare.reflect,prod.lift_fst,prod.lift_snd,GrpObj.comp_inv,ofMul_inv]

theorem surface_inverse_shear :
    V.surface ≫ V.matrix (F.integralRep incl (F.shear incl)⁻¹) =
      inverseShear V.E ≫ V.surface := by
  have := CurveSquare.proper V.E
  have := CurveSquare.integral V.E
  apply proper_ext
  intro x
  apply V.coord_injective
  rw [← Category.assoc,← Category.assoc,V.matrix_coord,V.surface_coord,V.surface_coord,
    ← F.product_action]
  rw [F.inverse_rows incl (T := Additive (pt ⟶ V.E))]
  simp only [integerRow,one_smul,zero_smul,zero_add,two_smul,Category.assoc,
    inverseShear,prod.lift_fst,prod.lift_snd,comp_mul,pow_two,ofMul_mul]

end CurvePower
end
end ACSP.Arithmetic.Dihedral
