import ACSP.BoundedPrimeSum

/-! # The negative signs of a nontrivial quadratic ray character have unbounded prime sum -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Hecke QuadraticForms FiniteIdeles SquareClasses
open scoped Classical nonZeroDivisors NumberField.AdeleRing
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)
local notation "Ad" => 𝔸ᶠ[K]ˣ
local notation "A₀" => (Ideal (𝓞 K))⁰
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion K v
local notation "ιᵥ" v:max => algebraMap K (HeightOneSpectrum.adicCompletion K v)
variable {S : Set (HeightOneSpectrum (𝓞 K))} {q : HeightOneSpectrum (𝓞 K)}
variable {a : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
    {π : HeightOneSpectrum (𝓞 K) → 𝔸ᶠ[K]ˣ}
    (hπ : ∀ v, Uniformizer v (π v))

namespace Ray
variable (R : Ray a S χ)

include hπ in
theorem sign_outside (out : q ∉ S) (s : ℝ) :
    mass s q.asIdeal = weighted R.coeff s q + 2 * portion {v | χ (π v) ≠ 1} s q := by
  rw [weighted,R.coeff_prime out (hπ q)]
  by_cases h : χ (π q) = 1
  · simp [portion,h]
  simp [portion,h,TwoLines.weight_neg h]
  ring

include hπ R in
theorem negative_primes (ne : χ ≠ 1) :
    ¬ BoundedPrimeSum {v | χ (π v) ≠ 1} := by
  rintro ⟨B,b⟩
  obtain ⟨C,c⟩ := BoundedPrimeSum.of_finite R.fin
  obtain ⟨D,d⟩ := R.prime_bound ne
  apply no_double_pole_near (K := K) (L := K) (C + D + 2 * B)
  filter_upwards [self_mem_nhdsWithin,b,c,d] with s hs bs cs ds
  have lo := (mass_primes K hs).hasSum
  have hi := ((portion_sum S hs).hasSum.add (weighted_sum R.coeff_bound hs).hasSum).add
    ((portion_sum {v | χ (π v) ≠ 1} hs).hasSum.mul_left (2:ℝ))
  have le : primes K s ≤ (∑' v, portion S s v) + primePart R.coeff s +
      2 * ∑' v, portion {v | χ (π v) ≠ 1} s v := by
    apply hasSum_le _ lo hi
    intro v
    by_cases h : v ∈ S
    · simp only [portion,Set.indicator_of_mem h,weighted,R.coeff_bad h,
        Complex.zero_re,zero_mul,add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (portion_nonneg _ _ _))
    rw [show portion S s v = 0 from Set.indicator_of_notMem h _,zero_add]
    exact (R.sign_outside hπ h s).le
  linarith only [bs,cs,ds,le]

end Ray

end
end ACSP.PrimeSeries
