import ACSP.NormTwistPrimes

/-! # Uniform real bounds for the Euler factors -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open Real

theorem lower_factor {x y : ℝ} (small : x ≤ 1/2) (bound : x^2 ≤ y) :
    1 ≤ (1-x)*exp (x + 2*y) := by
  have le : (1-x)*(x+2*y+1) ≤ (1-x)*exp (x + 2*y) :=
    mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)
  have h := mul_nonneg (show 0 ≤ 1-2*x by linarith) (sq_nonneg x)
  have b := mul_le_mul_of_nonneg_left bound (show 0 ≤ 1-x by linarith)
  nlinarith only [le,h,b]

theorem upper_factor {z : ℂ} {x y : ℝ} (hz : ‖z‖ ≤ 1) (bound : x^2 ≤ y) :
    ‖1-z*(x:ℂ)‖ ≤ exp (y-z.re*x) := by
  have e : ‖1-z*(x:ℂ)‖^2 = 1 + ‖z‖^2*(x*x) - 2*(z.re*x) := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_eq_norm_sq]
  have a : ‖z‖^2*(x*x) ≤ x^2 := by
    rw [← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _),← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [e,a,bound,sq_nonneg x]

variable {s : ℝ}

theorem square_mass (hs : 1 ≤ s) (v : Pl) : (mass s v.asIdeal)^2 ≤ mass 2 v.asIdeal := by
  have le := pow_le_pow_left₀ (mass_nonneg s _) (decreasing hs v) 2
  refine le.trans_eq ?_
  unfold mass
  rw [sq,← Real.rpow_add (norm_pos v)]
  norm_num

def primes (K : Type) [Field K] [NumberField K] (s : ℝ) :=
  ∑' v : HeightOneSpectrum (𝓞 K), mass s v.asIdeal

def weighted (χ : Idl →* ℂ) (s : ℝ) (v : Pl) :=
  (χ v.asIdeal).re * mass s v.asIdeal

def primePart (χ : Idl →* ℂ) (s : ℝ) := ∑' v : Pl, weighted χ s v

theorem weighted_sum {χ : Ideal (𝓞 K) →* ℂ} (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) :
    Summable (weighted χ s) := by
  refine (mass_primes K hs).of_norm_bounded fun v => ?_
  rw [weighted,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)]
  exact mul_le_of_le_one_left (mass_nonneg _ _) ((Complex.abs_re_le_norm _).trans (hz _))

end
end ACSP.PrimeSeries
