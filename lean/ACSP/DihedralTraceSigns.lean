import ACSP.RealTraceMatrix
import ACSP.DihedralRationalFrame

/-! # A trace with one negative coefficient

When Tr(a) is negative and Tr(ax) is zero, subtract the distinguished
real conjugate of x before squaring. The negative term disappears.
-/
namespace ACSP.Hermitian.Trace
open NumberField Module Inversion.Index
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "T" => Algebra.trace ℚ F
local notation "b₀" => Module.finBasis ℚ F
variable {σ : F →+* ℝ} {a x : F}

theorem positive (pos : ∀ τ : F →+* ℝ, 0 < τ a) : 0 < T a := by
  have t : (0 : ℝ) < (T a : ℝ) := by
    rw [trace_sum (b₀)]
    have : Nonempty (Fin (finrank ℚ F)) := Fin.pos_iff_nonempty.mp finrank_pos
    exact Finset.sum_pos (fun i _ => pos (real (b₀) i)) Finset.univ_nonempty
  exact_mod_cast t

theorem square_positive (away : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ a)
    (neg : T a < 0) (orth : T (a*x) = 0) (ne : x ≠ 0) : 0 < T (a*x^2) := by
  have good (τ : F →+* ℝ) : 0 ≤ τ a * (τ x - σ x)^2 := by
    by_cases e : τ = σ
    · simp [e]
    exact mul_nonneg (away τ e).le (sq_nonneg _)
  have t : 0 ≤ (T (a*x^2) : ℝ) - 2 * σ x * (T (a*x) : ℝ) + (σ x)^2 * (T a : ℝ) := by
    simp only [trace_sum (b₀),Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have e := good (real (b₀) i)
    simp only [map_mul,map_pow]
    nlinarith only [e]
  have h : (σ x)^2 * (T a : ℝ) < 0 := mul_neg_of_pos_of_neg
    (sq_pos_of_ne_zero ((map_ne_zero σ).mpr ne)) (by exact_mod_cast neg)
  rw [orth,Rat.cast_zero,mul_zero,sub_zero] at t
  have p : (0 : ℝ) < (T (a*x^2) : ℝ) := by linarith
  exact_mod_cast p

end
end ACSP.Hermitian.Trace
