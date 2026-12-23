import ACSP.EulerPolynomialShift

/-! # Determining a monomial from section bounds with bounded shifts -/
namespace ACSP.Polarization.Euler
open Filter Polynomial
noncomputable section

private theorem shifted_coeff_le {a b : ℤ} (r m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, a * (n:ℤ)^r ≤ b * ((n+m:ℕ):ℤ)^r) : a ≤ b := by
  have bound : (a:ℝ)^2 ≤ (b:ℝ)^2 := by
    apply shift_bound (p := X ^ r) (by simp) m
    filter_upwards [h] with n hn
    rw [eval_pow,eval_X,eval_pow,eval_X,← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (by exact_mod_cast ha) (by positivity))
    exact_mod_cast hn
  exact_mod_cast (sq_le_sq₀ (by exact_mod_cast ha : 0 ≤ (a:ℝ))
    (by exact_mod_cast hb : 0 ≤ (b:ℝ))).mp bound

private theorem shifted_degree_le {a b : ℤ} {r s : ℕ} (m : ℕ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, a * (n:ℤ)^r ≤ b * ((n+m:ℕ):ℤ)^s) : r ≤ s := by
  by_contra! lt
  suffices b + 1 ≤ b by omega
  apply shifted_coeff_le s m (by omega) hb
  filter_upwards [h,eventually_ge_atTop (b.natAbs+1)] with n hn big
  have k : (b + 1) ≤ (n:ℤ) := by omega
  refine le_trans ?_ hn
  calc
    _ ≤ (n:ℤ) * (n:ℤ)^s := mul_le_mul_of_nonneg_right k (by positivity)
    _ = (n:ℤ)^(s+1) := (pow_succ' _ _).symm
    _ ≤ (n:ℤ)^r := pow_le_pow_right₀ (by omega) lt
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by omega)

theorem shifted_monomials {a b : ℤ} {r s : ℕ} (l m : ℕ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, a * (n:ℤ)^r ≤ b * ((n+l:ℕ):ℤ)^s)
    (j : ∀ᶠ n : ℕ in atTop, b * (n:ℤ)^s ≤ a * ((n+m:ℕ):ℤ)^r) : a = b ∧ r = s := by
  have pos : 0 < b := by
    obtain ⟨n,hn,big⟩ := (h.and (eventually_ge_atTop 1)).exists
    have : 0 < a * (n:ℤ)^r := by positivity
    exact pos_of_mul_pos_left (this.trans_le hn) (by positivity)
  have eq := le_antisymm (shifted_degree_le l ha hb h) (shifted_degree_le m pos ha.le j)
  refine ⟨?_,eq⟩
  subst s
  exact le_antisymm (shifted_coeff_le r l ha.le hb h) (shifted_coeff_le r m hb ha.le j)

end
end ACSP.Polarization.Euler
#print axioms ACSP.Polarization.Euler.shifted_monomials
