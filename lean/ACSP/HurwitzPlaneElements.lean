import ACSP.HurwitzBlocksSymplectic

/-! # The rank one generators -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

def n (t : F) : L := Matrix.SpecialLinearGroup.transvection zero_ne_one (2*t)

def w (F : Type) [Field F] : SpecialLinearGroup (Fin 2) F :=
  ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two]⟩

theorem n_val (t : F) : (n t).val = !![1,2*t;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n,Matrix.SpecialLinearGroup.transvection, Matrix.transvection]

theorem n_add (t s : F) : n (t+s) = n t * n s := by
  apply Subtype.ext
  change _ = (n t).val * (n s).val
  rw [n_val,n_val,n_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_add,add_comm]

theorem w_lower (t : F) :
    w F * n (-t) * w F * w F * w F =
      Matrix.SpecialLinearGroup.transvection one_ne_zero (2*t) := by
  apply Subtype.ext
  change (w F).val * (n (-t)).val * (w F).val * (w F).val * (w F).val = _
  rw [n_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w,Matrix.SpecialLinearGroup.transvection,Matrix.transvection,
      Matrix.mul_apply,Fin.sum_univ_two]

end
end ACSP.Hurwitz.FiniteModel.Blocks
