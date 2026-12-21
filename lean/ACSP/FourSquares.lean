import ACSP.DefiniteNorm
import Mathlib.NumberTheory.SumFourSquares

/-! # Surjectivity of the Hamilton norm onto the positive rationals -/
namespace ACSP.Hermitian.QuaternionModel
open scoped Quaternion
noncomputable section

theorem four_squares (q : ℚ) (h : 0 ≤ q) :
    ∃ a b c d : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = q := by
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (q.num.toNat * q.den)
  have E : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 =
      (q.num : ℚ) * (q.den : ℚ) := by
    have en : (q.num.toNat : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
    rw [← en]
    exact_mod_cast e
  have nz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨a / (q.den : ℚ), b / (q.den : ℚ), c / (q.den : ℚ), d / (q.den : ℚ), ?_⟩
  rw [div_pow,div_pow,div_pow,div_pow,← add_div,← add_div,← add_div,E]
  calc
    _ = (q.num : ℚ) / (q.den : ℚ) := by field_simp
    _ = _ := q.num_div_den

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] {B : QuaternionModel ℚ D}

theorem hamilton_norm (ha : B.a = -1) (hb : B.b = -1) : B.NormTheorem := by
  intro q _ pos
  have h := pos (algebraMap ℚ ℝ)
  change 0 < (q : ℝ) at h
  rw [Rat.cast_pos] at h
  obtain ⟨a,b,c,d,e⟩ := four_squares q h.le
  refine ⟨B.equiv.symm ⟨a,b,c,d⟩,?_⟩
  rw [nrd_formula,B.equiv.apply_symm_apply,ha,hb]
  simpa only [neg_neg,one_mul] using e

end
end ACSP.Hermitian.QuaternionModel
