import ACSP.HurwitzThreeBlocks

/-! # The three determinant equations give the symplectic identity -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

theorem full_symplectic (g : Fin 3 → L) :
    full g ∈ Matrix.symplecticGroup (Fin 3) F := by
  have det (i : Fin 3) := (g i).property
  simp only [Matrix.det_fin_two] at det
  rw [SymplecticGroup.mem_iff]
  simp only [full,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,zero_add,add_zero,block,
    diagonal_transpose,diagonal_neg,diagonal_mul_diagonal,diagonal_add,fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;>
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  · ring
  · linear_combination -(det j)
  · linear_combination det j
  · ring

def embed : (Fin 3 → L) →* J₃ where
  toFun g := ⟨full g,full_symplectic g⟩
  map_one' := Subtype.ext full_one
  map_mul' g h := Subtype.ext (full_mul g h)

theorem embed_injective : Function.Injective (embed (F := F)) :=
  fun _ _ h => full_injective (congrArg Subtype.val h)

end
end ACSP.Hurwitz.FiniteModel.Blocks
