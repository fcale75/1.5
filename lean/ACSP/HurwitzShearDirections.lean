import ACSP.HurwitzArithmeticLevel
import ACSP.Transvections

/-! # Six directions suffice to generate the upper shears -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

open Words Presentation LevelSpace
open scoped commutatorElement
local notation "W₃" => Vec (Fin 3) F

def e₃ (F : Type) [Field F] (i : Fin 3) : Space F := Pi.single i 1

def directions (F : Type) [Field F] : Fin 6 → Space F :=
  ![e₃ F 0,e₃ F 1,e₃ F 2,e₃ F 0 + e₃ F 1,e₃ F 0 + e₃ F 2,e₃ F 1 + e₃ F 2]

def squareMatrix (v : Space F) : M₃ := vecMulVec v v

omit [Fintype F] in
theorem square_sym (v : Space F) : (squareMatrix v).IsSymm := transpose_vecMulVec v v

omit [Fintype F] in
theorem top_transvection (v : Space F) :
    upper (squareMatrix v) (square_sym v) = trv (Sum.elim v 0) (-1) := by
  apply eq_of_act
  intro x
  obtain ⟨u,w,rfl⟩ := Sp.split x
  rw [upper_act,trv_act,form_pair,zero_dotProduct,add_zero,neg_one_mul,neg_neg,squareMatrix,
    outer]
  ext (i|i) <;> simp

def weights (B : M₃) : Fin 6 → F :=
  ![B 0 0 - B 0 1 - B 0 2, B 1 1 - B 0 1 - B 1 2, B 2 2 - B 0 2 - B 1 2,
    B 0 1, B 0 2, B 1 2]

omit [Fintype F] in
theorem six_squares (B : M₃) (sym : B.IsSymm) :
    ∑ i, weights B i • squareMatrix (directions F i) = B := by
  have flip (i j : Fin 3) : B j i = B i j := congrArg (fun M : M₃ => M i j) sym.eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,weights,squareMatrix,directions,e₃,vecMulVec,Pi.single_apply,
      flip 0 1,flip 0 2,flip 1 2]

end
end ACSP.Hurwitz.FiniteModel
