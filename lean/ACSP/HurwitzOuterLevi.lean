import ACSP.HurwitzOuterCriterion

/-! # The Levi subgroup mixing the outer two coordinates -/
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

def outerMatrix (s : L) : M₃ :=
  !![s.val 0 0,0,s.val 0 1;0,1,0;s.val 1 0,0,s.val 1 1]

theorem outer_one : outerMatrix (1 : L) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outerMatrix]

theorem outer_mul (s t : L) : outerMatrix (s*t) = outerMatrix s * outerMatrix t := by
  have eq : (s*t).val = s.val * t.val := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outerMatrix,eq,Matrix.mul_apply,Fin.sum_univ_succ]

def outerGL : L →* GL (Fin 3) F where
  toFun s := ⟨outerMatrix s,outerMatrix s⁻¹,
    by rw [← outer_mul,mul_inv_cancel,outer_one],
    by rw [← outer_mul,inv_mul_cancel,outer_one]⟩
  map_one' := Units.ext outer_one
  map_mul' s t := Units.ext (outer_mul s t)

def mix : L →* J₃ := levi.comp outerGL

theorem mix_val (s : L) :
    (mix s).val = fromBlocks (outerMatrix s) 0 0 (outerMatrix s⁻¹)ᵀ := rfl

theorem fixes_line (s : L) (x : Space F) (h₀ : x 0 = 0) (h₂ : x 2 = 0) :
    (outerMatrix s)ᵀ *ᵥ x = x := by
  funext i
  fin_cases i <;> simp [outerMatrix,mulVec,dotProduct,Fin.sum_univ_succ,h₀,h₂]

end
end ACSP.Hurwitz.FiniteModel.Blocks
