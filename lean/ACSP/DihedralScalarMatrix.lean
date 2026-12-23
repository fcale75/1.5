import ACSP.DihedralRowSequence
import ACSP.DihedralMultiplicationInjection

/-! # Scalar matrices are multiplication on the product group scheme -/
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

omit [Fintype I] [DecidableEq I] [IsAlgClosed k] in
theorem commutative : IsCommMonObj V.X := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro Z
  refine ⟨⟨fun a b => Fan.IsLimit.hom_ext V.prod _ _ ?_⟩⟩
  intro i
  change (a*b) ≫ V.p i = (b*a) ≫ V.p i
  rw [mul_comp,mul_comp,mul_comm]

theorem scalar_matrix (n : ℕ) : V.matrix (n • 1) = (𝟙 V.X)^n := by
  apply proper_ext
  intro x
  apply V.coord_injective
  rw [V.matrix_coord,comp_pow,Category.comp_id,← Nat.cast_smul_eq_nsmul (Matrix I I O) n,
    smul_eq_mul,_root_.mul_one,Nat.cast_smul_eq_nsmul]
  funext i
  rw [Pi.smul_apply,coord,coord,pow_comp,ofMul_pow]

end CurvePower
end
end ACSP.Arithmetic.Dihedral
