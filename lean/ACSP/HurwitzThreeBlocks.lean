import ACSP.HurwitzLevelCriterion
import ACSP.HurwitzPlaneGenerators

/-! # Independent actions on three symplectic pairs -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

def block (g : Fin 3 → L) (r s : Fin 2) : M₃ :=
  Matrix.diagonal (fun i => (g i).val r s)

def full (g : Fin 3 → L) : M₆ :=
  fromBlocks (block g 0 0) (block g 0 1) (block g 1 0) (block g 1 1)

theorem full_one : full (1 : Fin 3 → L) = 1 := by
  simp [full,block]

theorem full_mul (g h : Fin 3 → L) : full (g*h) = full g * full h := by
  simp only [full,fromBlocks_multiply,block,Pi.mul_apply,show ∀ a b : L, (a*b).val = a.val * b.val from fun _ _ => rfl,
    Matrix.mul_apply,Fin.sum_univ_two,diagonal_mul_diagonal,diagonal_add]

theorem full_injective : Function.Injective (full (F := F)) := by
  intro g h e
  simp only [full,fromBlocks_inj,block,diagonal_injective.eq_iff] at e
  funext i
  apply Matrix.SpecialLinearGroup.ext
  intro r s
  fin_cases r <;> fin_cases s
  · exact congrFun e.1 i
  · exact congrFun e.2.1 i
  · exact congrFun e.2.2.1 i
  · exact congrFun e.2.2.2 i

end
end ACSP.Hurwitz.FiniteModel.Blocks
