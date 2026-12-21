import ACSP.PrimeProgressions

/-! # The Dedekind zeta function as an absolutely convergent sum over ideals -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)

def mass (s : ℝ) (I : Ideal (𝓞 K)) : ℝ := (I.absNorm : ℝ)^(-s)

def coeff (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

theorem mass_nonneg (s : ℝ) (I : Ideal (𝓞 K)) : 0 ≤ mass s I := by unfold mass; positivity

theorem mass_mul (s : ℝ) (I J : Ideal (𝓞 K)) : mass s (I*J) = mass s I * mass s J := by
  simp [mass,Real.mul_rpow]

-- The coefficient count also used in the proof of the class number formula.
theorem coeff_growth (K : Type) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, coeff K j) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_le,coeff,← Nat.cast_sum]
  congr
  rw [← add_left_inj 1,← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem coeff_summable (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => (coeff K n : ℂ)) (s:ℂ) := by
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg _ _ zero_le_one hs
  · exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K)
      (by simpa using coeff_growth K)
  exact fun _ => Nat.cast_nonneg _

theorem mass_fiber (s : ℝ) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, mass s I.val) = coeff K n * (n:ℝ)^(-s) := by
  have e (I : {I : Ideal (𝓞 K) // I.absNorm = n}) : mass s I.val = (n:ℝ)^(-s) := by
    rw [mass,I.property]
  simp only [e,tsum_const,nsmul_eq_mul,coeff]

theorem summable (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (mass (K := K) s) := by
  rw [← (Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => ?_)).mpr ?_
  · exact mass_nonneg _ _
  constructor
  · intro n
    have : Finite {I : Ideal (𝓞 K) // I.absNorm = n} := (finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  change Summable (fun n => ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, mass s I.val)
  simp_rw [mass_fiber]
  refine (coeff_summable K hs).norm.congr (fun n => ?_)
  rw [LSeries.norm_term_eq,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ coeff K n from Nat.cast_nonneg _)]
  split_ifs with e
  · subst n
    simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

theorem zeta (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    dedekindZeta K s = ((∑' I : Ideal (𝓞 K), mass s I : ℝ) : ℂ) := by
  have su := ((Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)).summable_iff (f := mass s)).mpr (summable K hs)
  rw [← (Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)).tsum_eq (mass s)]
  erw [su.tsum_sigma]
  change _ = ((∑' n, ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, mass s I.val : ℝ) : ℂ)
  rw [Complex.ofReal_tsum]
  unfold dedekindZeta LSeries
  apply tsum_congr
  intro n
  rw [mass_fiber]
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
  rw [LSeries.term_of_ne_zero hn,Real.rpow_neg (Nat.cast_nonneg _),Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_cpow (Nat.cast_nonneg _),div_eq_mul_inv]
  simp [coeff]

end
end ACSP.PrimeSeries
