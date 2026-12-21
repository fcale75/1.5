import ACSP.DivisionReduction

/-! # Convergence under repeated squaring in a local division algebra -/
namespace ACSP.OddDivision
open Filter Topology
noncomputable section
variable {A : Type} [NormedDivisionRing A] [IsUltrametricDist A]

theorem square_bound (x : A) :
    ‖x^2-1‖ ≤ max ‖(2:A)‖ ‖x-1‖ * ‖x-1‖ := by
  have e : x^2-1 = (2+(x-1))*(x-1) := by
    rw [show (2:A) = 1+1 by norm_num,add_assoc,add_sub_cancel,add_mul,one_mul,mul_sub,
      mul_one,sq]
    abel
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (norm_nonneg _)

theorem square_limit (two : ‖(2:A)‖ < 1) (x : A) (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (2^n : ℕ)) atTop (𝓝 1) := by
  let c := max ‖(2:A)‖ ‖x-1‖
  have hc : c < 1 := max_lt two h
  have pos : 0 ≤ c := (norm_nonneg _).trans (le_max_left _ _)
  have bd (n : ℕ) : ‖x^(2^n : ℕ)-1‖ ≤ c^n * ‖x-1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have small : ‖x^(2^n : ℕ)-1‖ ≤ c :=
        ih.trans ((mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ pos hc.le)).trans (le_max_right _ _))
      rw [pow_succ 2,pow_mul,pow_succ' c,mul_assoc c]
      exact (square_bound _).trans (mul_le_mul (max_le (le_max_left _ _) small) ih
        (norm_nonneg _) pos)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) bd
    (by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one pos hc).mul_const ‖x-1‖)

end
end ACSP.OddDivision

