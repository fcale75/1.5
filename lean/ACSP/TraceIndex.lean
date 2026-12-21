import ACSP.IndexInertia
import ACSP.RealTraceMatrix

/-!
# The index of the line bundles on the factors of A

After pullback by an isogeny the symmetric homomorphism is a
positive multiple of the trace matrix. The square of the Euler
polynomial is determined by the degree. The sign of the polynomial
and multiplication by the degree of the isogeny do not affect roots.
-/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Polynomial
noncomputable section
variable {F I : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I]

theorem euler_square (P : Polynomial ℝ) (T : Matrix I I ℝ) {degree : ℝ}
    (rr : ∀ n : ℕ, (degree * P.eval (n : ℝ))^2 = ((scalar I (n : ℝ) + T).det)^2) :
    (C degree * P)^2 = (-T).charpoly^2 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [eval_pow, eval_mul, eval_C, eval_pow, Matrix.eval_charpoly, sub_neg_eq_add, rr]

theorem euler_ne (P : Polynomial ℝ) (T : Matrix I I ℝ) {degree : ℝ}
    (rr : ∀ n : ℕ, (degree * P.eval (n : ℝ))^2 = ((scalar I (n : ℝ) + T).det)^2) :
    P ≠ 0 := by
  have e := euler_square P T rr
  intro h
  rw [h, mul_zero, zero_pow (by decide)] at e
  exact pow_ne_zero 2 (Matrix.charpoly_monic (-T)).ne_zero e.symm

theorem euler_roots (P : Polynomial ℝ) (T : Matrix I I ℝ) {degree : ℝ} (hd : degree ≠ 0)
    (rr : ∀ n : ℕ, (degree * P.eval (n : ℝ))^2 = ((scalar I (n : ℝ) + T).det)^2) :
    P.roots = (-T).charpoly.roots := by
  have e := euler_square P T rr
  rw [← roots_C_mul P hd]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · rw [h]
  · rw [h, roots_neg]

theorem index (b : Basis I ℚ F) (d : F) (P : Polynomial ℝ)
    {r degree : ℝ} (hr : 0 < r) (hd : degree ≠ 0)
    (rr : ∀ n : ℕ, (degree * P.eval (n : ℝ))^2 = ((scalar I (n : ℝ) + r • form b d).det)^2) :
    positiveRoots P = {i | real b i d < 0}.ncard := by
  have eq : r • form b d =
      (coordinates b)ᵀ * diagonal (r • (fun i => real b i d)) * coordinates b := by
    rw [form_eq, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  have rootsEq : positiveRoots P = positiveRoots (-(r • form b d)).charpoly := by
    unfold positiveRoots
    rw [euler_roots P _ hd rr]
  rw [rootsEq, count (coordinates_unit b) eq]
  congr 1
  ext i
  change r * real b i d < 0 ↔ real b i d < 0
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hr (b := real b i d) (c := 0))

theorem zero (b : Basis I ℚ F) {d : F} (pos : ∀ σ : F →+* ℝ, 0 < σ d)
    (P : Polynomial ℝ) {r degree : ℝ} (hr : 0 < r) (hd : degree ≠ 0)
    (rr : ∀ n : ℕ, (degree * P.eval (n : ℝ))^2 = ((scalar I (n : ℝ) + r • form b d).det)^2) :
    positiveRoots P = 0 := by
  have he : {i | real b i d < 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i => (pos (real b i)).not_gt
  rw [index b d P hr hd rr, he, Set.ncard_empty]

theorem one (b : Basis I ℚ F) {d : F} {σ : F →+* ℝ} (neg : σ d < 0)
    (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ d)
    (P : Polynomial ℝ) {r degree : ℝ} (hr : 0 < r) (hd : degree ≠ 0)
    (rr : ∀ n : ℕ, (degree * P.eval (n : ℝ))^2 = ((scalar I (n : ℝ) + r • form b d).det)^2) :
    positiveRoots P = 1 := by
  obtain ⟨j,rfl⟩ := (real_bijective b).surjective σ
  have he : {i | real b i d < 0} = {j} := by
    ext i
    exact ⟨fun h => by
      by_contra ne
      exact (pos _ ((real_bijective b).injective.ne ne)).not_gt h,
      fun h => by rw [Set.mem_singleton_iff] at h; exact h.symm ▸ neg⟩
  rw [index b d P hr hd rr, he, Set.ncard_singleton]

end
end ACSP.Inversion.Index
