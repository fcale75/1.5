import ACSP.HurwitzAxisAndSwap

/-! # The square of the interchange and its two cosets -/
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

theorem swap_square :
    mix (w F) * mix (w F) = inclusion (firstSign * lastSign) := by
  have eq : (w F * w F).val = -1 := by
    change (w F).val * (w F).val = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w,Matrix.mul_apply,Fin.sum_univ_two]
  have prod : firstSign (F := F) * lastSign = (w F * w F,1,w F * w F) := by
    simp [firstSign,lastSign]
  rw [prod]
  apply Subtype.ext
  change (mix (w F)).val * (mix (w F)).val =
    full (vector (w F * w F,1,w F * w F))
  rw [mix_val,orthogonal,fromBlocks_multiply]
  simp only [full,fromBlocks_inj,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [outerMatrix,Matrix.mul_apply,Fin.sum_univ_succ,block,vector,eq] <;> simp [w]

theorem separate (x y : Triple) :
    inclusion x ≠ mix (w F) * inclusion y := by
  intro h
  have e : inclusion (x*y⁻¹) = mix (w F) := by
    rw [map_mul,map_inv,h,mul_assoc,mul_inv_cancel,mul_one]
  have v := congrArg (fun g : J₃ => g.val (.inl 2) (.inl 0)) e
  change block (vector (x*y⁻¹)) 0 0 2 0 = outerMatrix (w F) 2 0 at v
  simp [block,outerMatrix,w] at v

end
end ACSP.Hurwitz.FiniteModel.Blocks
