import ACSP.HurwitzOuterLevi

/-! # Linear changes of the outside coordinates commute with the middle factor -/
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

theorem middle_single (s : L) (a : F) :
    outerMatrix s * single 1 1 a = single 1 1 a ∧
    single 1 1 a * outerMatrix s = single 1 1 a := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [outerMatrix,Matrix.mul_apply,Fin.sum_univ_succ]

theorem middle_transpose (s : L) (a : F) :
    (outerMatrix s)ᵀ * single 1 1 a = single 1 1 a ∧
    single 1 1 a * (outerMatrix s)ᵀ = single 1 1 a := by
  have h := middle_single s a
  exact ⟨by simpa using congrArg Matrix.transpose h.2,
    by simpa using congrArg Matrix.transpose h.1⟩

theorem commute_middle (s x : L) : mix s * axis 1 x = axis 1 x * mix s := by
  apply Subtype.ext
  change (mix s).val * full (unitAt 1 x) = full (unitAt 1 x) * (mix s).val
  rw [mix_val]
  simp [full,fromBlocks_multiply,block_axis,Matrix.mul_add,Matrix.add_mul,
    (middle_single _ _).1,(middle_single _ _).2,
    (middle_transpose _ _).1,(middle_transpose _ _).2]

end
end ACSP.Hurwitz.FiniteModel.Blocks
