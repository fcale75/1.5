import ACSP.HurwitzMiddleCommutation

/-! # The signed interchange normalizes the three plane groups -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation
open scoped Matrix

def reverse : Triple →* Triple where
  toFun x := (x.2.2,x.2.1,x.1)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem orthogonal : (outerMatrix (w F)⁻¹)ᵀ = outerMatrix (w F) := by
  have e : (outerMatrix (w F))ᵀ * outerMatrix (w F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w,outerMatrix,Matrix.mul_apply,Fin.sum_univ_succ]
  have t : (outerMatrix (w F))ᵀ = outerMatrix (w F)⁻¹ := by
    calc
      _ = (outerMatrix (w F))ᵀ * (outerMatrix (w F) * outerMatrix (w F)⁻¹) := by
        rw [← outer_mul,mul_inv_cancel,outer_one,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,e,Matrix.one_mul]
  rw [← t,transpose_transpose]

theorem reverse_block (x : Triple) (r s : Fin 2) :
    outerMatrix (w F) * block (vector (reverse x)) r s =
      block (vector x) r s * outerMatrix (w F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w,outerMatrix,block,vector,reverse,Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem interchange (x : Triple) :
    mix (w F) * inclusion (reverse x) = inclusion x * mix (w F) := by
  apply Subtype.ext
  change (mix (w F)).val * full (vector (reverse x)) =
    full (vector x) * (mix (w F)).val
  rw [mix_val,orthogonal]
  simp [full,fromBlocks_multiply,reverse_block]

end
end ACSP.Hurwitz.FiniteModel.Blocks
