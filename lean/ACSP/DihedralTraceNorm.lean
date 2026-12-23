import ACSP.DihedralWeightedTrace

/-! # The trace of the quaternionic norm on the orthogonal complement of the rational line -/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
variable {R B} (M : BaseChange R B)
variable [IsTotallyReal F] {σ : F →+* ℝ} {a : F}
    (away : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ a) (neg : Algebra.trace ℚ F a < 0)

include M away neg in
theorem norm_complement (defi : R.definite) (q : E) (h : transfer R B (e₀ a * q) = 0) :
    0 ≤ T (a * B.nrd q) ∧ (T (a * B.nrd q) = 0 → q = 0) := by
  obtain ⟨r,i,j,k⟩ := trace_coordinates_zero h
  obtain ⟨r₀,r₁⟩ := weighted_square away neg r
  obtain ⟨i₀,i₁⟩ := weighted_square away neg i
  obtain ⟨j₀,j₁⟩ := weighted_square away neg j
  obtain ⟨k₀,k₁⟩ := weighted_square away neg k
  have f : R.a < 0 ∧ R.b < 0 := by
    have t := defi (algebraMap ℚ ℝ)
    change (R.a : ℝ) < 0 ∧ (R.b : ℝ) < 0 at t
    exact_mod_cast t
  have u := neg_pos.mpr f.1
  have v := neg_pos.mpr f.2
  rw [norm_expansion M]
  have si := mul_nonneg u.le i₀
  have sj := mul_nonneg v.le j₀
  have sk := mul_nonneg (mul_pos u v).le k₀
  refine ⟨add_nonneg (add_nonneg (add_nonneg r₀ si) sj) sk,?_⟩
  intro e
  apply B.equiv.injective
  rw [map_zero]
  apply QuaternionAlgebra.ext
  · exact r₁ (by linarith only [si,sj,sk,r₀,e])
  · exact i₁ ((mul_eq_zero.mp (show (-R.a)*T (a*(B.equiv q).imI^2) = 0 by
      linarith only [si,sj,sk,r₀,e])).resolve_left u.ne')
  · exact j₁ ((mul_eq_zero.mp (show (-R.b)*T (a*(B.equiv q).imJ^2) = 0 by
      linarith only [si,sj,sk,r₀,e])).resolve_left v.ne')
  exact k₁ ((mul_eq_zero.mp (show (-R.a)*(-R.b)*T (a*(B.equiv q).imK^2) = 0 by
    linarith only [si,sj,sk,r₀,e])).resolve_left (mul_pos u v).ne')

end
end ACSP.Hermitian.Trace
