import ACSP.IdealEulerFactors

/-! # A bound for the first order term of an Euler factor -/
namespace ACSP.PrimeSeries
noncomputable section
open Filter Topology

/-- Compare the Euler factors at two real arguments. -/
def factor (z : ℂ) (x y : ℝ) : ℂ := (1 - z*y) / (1 - z*x)

def major (x y : ℝ) : ℝ := (1-y)/(1-x)

variable {x y : ℝ} {z : ℂ}

theorem major_sub (lt : x < 1) : major x y - 1 = (x-y)/(1-x) := by
  unfold major
  rw [div_sub_one (sub_ne_zero.mpr lt.ne')]
  ring

theorem major_ge_one (le : y ≤ x) (lt : x < 1) : 1 ≤ major x y :=
  sub_nonneg.mp ((major_sub lt).symm ▸ div_nonneg (sub_nonneg.mpr le) (sub_pos.mpr lt).le)

theorem major_error (pos : 0 ≤ x) (le : y ≤ x) (lt : x ≤ 1/2) :
    major x y - 1 - (x-y) ≤ 2*x*(x-y) := by
  have h : x < 1 := by linarith
  rw [major_sub h,sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr h)]
  have a : 0 ≤ x*(x-y)*(1-2*x) :=
    mul_nonneg (mul_nonneg pos (sub_nonneg.mpr le)) (by linarith)
  linarith

theorem factor_bounds (hz : ‖z‖ ≤ 1) (pos : 0 ≤ x) (le : y ≤ x) (lt : x < 1) :
    ‖factor z x y - 1‖ ≤ major x y - 1 ∧
    ‖factor z x y - 1 - z*(↑(x-y) : ℂ)‖ ≤ major x y - 1 - (x-y) := by
  have a : ‖z*(x:ℂ)‖ ≤ x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
    exact mul_le_of_le_one_left pos hz
  have b : 1-x ≤ ‖1-z*(x:ℂ)‖ := by
    have k := norm_sub_norm_le (1:ℂ) (z*(x:ℂ))
    rw [norm_one] at k
    linarith
  have nz : (1-z*(x:ℂ)) ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr lt).trans_le b)
  have eq : factor z x y - 1 = z*(↑(x-y) : ℂ)/(1-z*x) := by
    rw [factor,div_sub_one nz,Complex.ofReal_sub]
    ring
  have bound : ‖factor z x y - 1‖ ≤ major x y - 1 := by
    rw [eq,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le),
      major_sub lt]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr le) hz)
      (norm_nonneg _)).trans (div_le_div_of_nonneg_left (sub_nonneg.mpr le) (sub_pos.mpr lt) b)
  refine ⟨bound,?_⟩
  have err : factor z x y - 1 - z*(↑(x-y) : ℂ) = (factor z x y - 1)*(z*x) := by
    rw [eq]
    field_simp
    ring
  have err' : major x y - 1 - (x-y) = (major x y - 1)*x := by
    rw [major_sub lt]
    have := ne_of_gt (sub_pos.mpr lt)
    field_simp
    ring
  rw [err,err',norm_mul]
  exact mul_le_mul bound a (norm_nonneg _) (sub_nonneg.mpr (major_ge_one le lt))

end
end ACSP.PrimeSeries
