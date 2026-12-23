import ACSP.PlaneAxes
import ACSP.DihedralRowsAdd

/-! # Matrix relations for a shear and the involution negating its plane -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

variable (i : I)
local notation "A" => ReflectionRoot.first (P := K) i
local notation "d" => 1 - (A) - (A)

def planeMinus (i : I) (K : Type) [Field K] : GroupSp I K := h i (-1 : Kˣ)

theorem planeMinus_matrix :
    (planeMinus i K).val = fromBlocks (d) 0 0 (d) := by
  rw [planeMinus,h_matrix]
  simp [sub_eq_add_neg]

theorem planeMinus_sq : planeMinus i K * planeMinus i K = 1 := by
  rw [planeMinus,h_mul,neg_mul_neg,one_mul]
  apply Subtype.ext
  rw [h_matrix]
  change _ = (1 : Matrix (I ⊕ I) (I ⊕ I) K)
  simp

theorem planeMinus_trace :
    (planeMinus i K).val.trace - (1 : GroupSp I K).val.trace = -4 := by
  rw [planeMinus_matrix]
  have e : (1 : GroupSp I K).val =
      fromBlocks (1 : Matrix I I K) 0 0 (1 : Matrix I I K) := fromBlocks_one.symm
  rw [e]
  have tr (M : Matrix I I K) : (fromBlocks M 0 0 M).trace = M.trace + M.trace := by
    simp [Matrix.trace,Fintype.sum_sum_type]
  rw [tr,tr,trace_sub,trace_sub,ReflectionRoot.first,trace_diagonal]
  simp
  ring

theorem planeMinus_left :
    (x i (1:K)).val + (planeMinus i K * x i (1:K)).val =
      (1 : GroupSp I K).val + (planeMinus i K).val := by
  have e : (d) * (A) = -(A) := by
    rw [Matrix.sub_mul,ReflectionRoot.reverse,ReflectionRoot.idempotent,zero_sub]
  let u := fromBlocks (1 : Matrix I I K) ((1:K) • A) 0 (1 : Matrix I I K)
  change u + (planeMinus i K).val * u = 1 + (planeMinus i K).val
  unfold u
  rw [planeMinus_matrix,one_smul,fromBlocks_multiply,← fromBlocks_one,fromBlocks_add,fromBlocks_add]
  simp [e]

theorem planeMinus_right :
    (x i (1:K)).val + (x i (1:K) * planeMinus i K).val =
      (1 : GroupSp I K).val + (planeMinus i K).val := by
  have e : (A) * (d) = -(A) := by
    rw [Matrix.mul_sub,ReflectionRoot.orthogonal,ReflectionRoot.idempotent,zero_sub]
  let u := fromBlocks (1 : Matrix I I K) ((1:K) • A) 0 (1 : Matrix I I K)
  change u + u * (planeMinus i K).val = 1 + (planeMinus i K).val
  unfold u
  rw [planeMinus_matrix,one_smul,fromBlocks_multiply,← fromBlocks_one,fromBlocks_add,fromBlocks_add]
  simp [e]

theorem shear_sum (s t : K) :
    (x i s).val + (x i t).val = (1 : GroupSp I K).val + (x i (s+t)).val := by
  apply (matrix_sum_iff _ _ _ _).mpr
  intro z
  rw [axis_x,axis_x,axis_x,transv_act,transv_act,transv_act,act_one,neg_add,add_mul,add_smul]
  abel

theorem shear_mul (s t : K) : x i (s+t) = x i s * x i t := by
  rw [axis_x,axis_x,axis_x,neg_add,transv_add]

theorem shear_ne : x i (1:K) ≠ 1 := by
  intro e
  have z := x_column i (1:K)
  rw [e] at z
  change (1 : Matrix (I ⊕ I) (I ⊕ I) K) (.inl i) (.inr i) = 1 at z
  simp at z

end
end ACSP.Sp.RankOne
