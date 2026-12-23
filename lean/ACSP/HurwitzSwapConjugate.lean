import ACSP.HurwitzBinaryCoset

/-! # The unsigned interchange is conjugate to negation on the first plane -/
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

def minusFirst (F : Type) [Field F] : GL (Fin 3) F :=
  let D := Matrix.diagonal ![(-1:F),1,1]
  have sq : D*D = 1 := by
    unfold D
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  ⟨D,D,sq,sq⟩

theorem sign_levi : inclusion (firstSign (F := F)) = levi (minusFirst F) := by
  have eq : (w F * w F).val = -1 := by
    change (w F).val * (w F).val = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w,Matrix.mul_apply,Fin.sum_univ_two]
  apply Subtype.ext
  change full (vector firstSign) = fromBlocks (minusFirst F).val 0 0 (minusFirst F).invᵀ
  rw [full,fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [block,vector,firstSign,eq,minusFirst]

theorem sign_square : firstSign (F := F) * firstSign = 1 := by
  apply inclusion_injective
  rw [map_mul,map_one,sign_levi,← map_mul]
  have e : minusFirst F * minusFirst F = 1 := Units.ext (minusFirst F).val_inv
  rw [e,map_one]

theorem unsigned_conjugate (two : (2:F) ≠ 0) :
    ∃ c : J₃, c * inclusion firstSign = mix (w F) * inclusion firstSign * c := by
  let t : L := ⟨!![1,-(2:F)⁻¹;1,(2:F)⁻¹],by
    simp [Matrix.det_fin_two,← two_mul,two]⟩
  have eq : outerGL t * minusFirst F = outerGL (w F) * minusFirst F * outerGL t := by
    apply Units.ext
    change outerMatrix t * (minusFirst F).val =
      outerMatrix (w F) * (minusFirst F).val * outerMatrix t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [outerMatrix,minusFirst,w,t,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal_apply,vecMul,dotProduct]
  refine ⟨mix t,?_⟩
  rw [sign_levi]
  exact (map_mul levi _ _).symm.trans ((congrArg levi eq).trans (by rw [map_mul,map_mul]; rfl))

end
end ACSP.Hurwitz.FiniteModel.Blocks
