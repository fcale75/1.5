import ACSP.ReducedTraceBound
import Mathlib.Analysis.Real.Sqrt

/-! # The absolute value on a quaternion division algebra -/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section

variable {K D : Type} [NormedField K] [DivisionRing D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D)
local notation "ι" => algebraMap K D

def absolute (x : D) := Real.sqrt ‖B.nrd x‖

theorem absolute_nonneg (x : D) : 0 ≤ B.absolute x := Real.sqrt_nonneg _

theorem absolute_zero (x : D) : B.absolute x = 0 ↔ x = 0 := by
  rw [absolute,Real.sqrt_eq_zero (norm_nonneg _),norm_eq_zero,B.nrd_eq_zero]

theorem absolute_mul (x y : D) : B.absolute (x*y) = B.absolute x * B.absolute y := by
  rw [absolute,nrd_mul,norm_mul,Real.sqrt_mul (norm_nonneg _)]
  rfl

theorem absolute_scalar (x : K) : B.absolute (ι x) = ‖x‖ := by
  rw [absolute,nrd_field,norm_pow,Real.sqrt_sq (norm_nonneg _)]

theorem absolute_neg (x : D) : B.absolute (-x) = B.absolute x := by
  rw [← neg_one_mul,← map_one (algebraMap K D),← map_neg,absolute_mul,absolute_scalar,norm_neg,
    norm_one,one_mul]

theorem absolute_star (x : D) : B.absolute (star x) = B.absolute x := by
  have h : B.nrd (star x) = B.nrd x := by
    apply (algebraMap K D).injective
    rw [nrd_scalar,nrd_scalar,star_star,B.comm]
  rw [absolute,h,absolute]

variable [CompleteSpace K] [CharZero K] [IsUltrametricDist K]

theorem nrd_add_bound (x y : D) (h : ‖B.nrd y‖ ≤ ‖B.nrd x‖) :
    ‖B.nrd (x+y)‖ ≤ ‖B.nrd x‖ := by
  by_cases zx : x = 0
  · simpa [zx] using h
  have nx := norm_pos_iff.mpr (mt (B.nrd_eq_zero x).mp zx)
  have eq : x * (x⁻¹ * y) = y := mul_inv_cancel_left₀ zx y
  have small : ‖B.nrd (x⁻¹ * y)‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ nx
    rw [← norm_mul,← nrd_mul,eq,mul_one]
    exact h
  have fact : x+y = x * (1 + x⁻¹*y) := by rw [mul_add,mul_one,eq]
  rw [fact,nrd_mul,norm_mul]
  exact mul_le_of_le_one_right nx.le (B.nrd_one_add _ small)

theorem absolute_ultra (x y : D) :
    B.absolute (x+y) ≤ max (B.absolute x) (B.absolute y) := by
  rcases le_total ‖B.nrd y‖ ‖B.nrd x‖ with h|h
  · exact (Real.sqrt_le_sqrt (B.nrd_add_bound x y h)).trans (le_max_left _ _)
  rw [add_comm]
  exact (Real.sqrt_le_sqrt (B.nrd_add_bound y x h)).trans (le_max_right _ _)

def additiveNorm : AddGroupNorm D where
  toFun := B.absolute
  map_zero' := (B.absolute_zero 0).mpr rfl
  add_le' x y := (B.absolute_ultra x y).trans
    (max_le (le_add_of_nonneg_right (B.absolute_nonneg _)) (le_add_of_nonneg_left (B.absolute_nonneg _)))
  neg' := B.absolute_neg
  eq_zero_of_map_eq_zero' x := (B.absolute_zero x).mp

end
end ACSP.Hermitian.QuaternionModel
