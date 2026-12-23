import ACSP.EulerPolynomialShift

namespace ACSP.Polarization.Euler
open Filter Polynomial Topology
noncomputable section
set_option maxHeartbeats 1100000

variable {p q : ℝ[X]}

/-- The leading comparison for the structure sheaf determines the
constant in the squared Riemann--Roch identity. -/
theorem square_constant (nz : q ≠ 0) {c d : ℝ}
    (sq : ∀ n : ℕ, (p.eval (n:ℝ))^2 = c * (q.eval (n:ℝ))^2)
    (l r : ℕ)
    (lower : ∀ᶠ n : ℕ in atTop, 0 ≤ d * q.eval (n:ℝ) ∧
      d * q.eval (n:ℝ) ≤ p.eval ((n+l : ℕ) : ℝ))
    (upper : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n:ℝ) ∧
      p.eval (n:ℝ) ≤ d * q.eval ((n+r : ℕ) : ℝ)) : c = d^2 := by
  apply le_antisymm
  · apply shift_bound nz r
    filter_upwards [upper] with n hn
    rw [← sq,← mul_pow]
    exact pow_le_pow_left₀ hn.1 hn.2 2
  · apply shift_bound nz l
    filter_upwards [lower] with n hn
    rw [← sq,← mul_pow]
    exact pow_le_pow_left₀ hn.1 hn.2 2

/-- Large twists fix the sign. Polynomiality then gives the value at
zero even for a line of negative Euler characteristic. -/
theorem scale_at_zero {d : ℝ} (hd : 0 ≤ d)
    (sq : ∀ n : ℕ, (p.eval (n:ℝ))^2 = d^2 * (q.eval (n:ℝ))^2)
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n:ℝ))
    (hq : ∀ᶠ n : ℕ in atTop, 0 ≤ q.eval (n:ℝ)) :
    p.eval 0 = d * q.eval 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp.and hq)
  have eq : p = C d * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun t : ℕ => ((N+t : ℕ) : ℝ)) :=
      fun _ _ h => Nat.add_left_cancel (Nat.cast_injective h)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,v⟩ := hN (N+t) (Nat.le_add_right _ _)
    simp only [Set.mem_ofPred_eq,eval_mul,eval_C]
    apply (sq_eq_sq₀ u (mul_nonneg hd v)).mp
    rw [mul_pow,sq]
  rw [eq,eval_mul,eval_C]

end
end ACSP.Polarization.Euler
