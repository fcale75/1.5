import ACSP.IdealZetaRatio

/-! # Control of the difference of two twisted prime sums -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

def delta (s t : ℝ) (v : Pl) : ℝ := mass s v.asIdeal - mass t v.asIdeal

def errorTerm (s t : ℝ) (v : Pl) : ℝ := 2 * mass s v.asIdeal * delta s t v

def residual (K : Type) [Field K] [NumberField K] (s t : ℝ) :=
  ∑' v : HeightOneSpectrum (𝓞 K), errorTerm s t v

def primeSum (χ : Idl →* ℂ) (s t : ℝ) : ℂ :=
  ∑' v : Pl, χ v.asIdeal * (delta s t v : ℂ)

variable {s t : ℝ} {χ : Ideal (𝓞 K) →* ℂ}

theorem norm_pos (v : Pl) : 0 < (v.asIdeal.absNorm : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))

theorem decreasing (st : s ≤ t) (v : Pl) : mass t v.asIdeal ≤ mass s v.asIdeal := by
  have h : 1 ≤ (v.asIdeal.absNorm:ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
  exact Real.rpow_le_rpow_of_exponent_le h (neg_le_neg st)

theorem prime_le (hs : 1 ≤ s) (v : Pl) : mass s v.asIdeal ≤ Counting.weight v.asIdeal :=
  (decreasing hs v).trans (by simp [mass,Counting.weight,Real.rpow_neg (norm_pos v).le])

theorem mass_primes (K : Type) [Field K] [NumberField K] (hs : 1 < s) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => mass s v.asIdeal) :=
  (summable K hs).comp_injective HeightOneSpectrum.asIdeal_injective

theorem prime_summable (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) (st : s ≤ t) :
    Summable (fun v : Pl => χ v.asIdeal * (delta s t v : ℂ)) := by
  apply Summable.of_norm_bounded ((mass_primes K hs).sub (mass_primes K (hs.trans_le st)))
  intro v
  have d : 0 ≤ delta s t v := sub_nonneg.mpr (decreasing st v)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d]
  exact mul_le_of_le_one_left d (hz _)

theorem error_bound (hs : 1 ≤ s) (st : s ≤ t) (v : Pl) :
    ‖errorTerm s t v‖ ≤ 2 * mass 2 v.asIdeal := by
  have h := decreasing hs v
  have d : 0 ≤ delta s t v := sub_nonneg.mpr (decreasing st v)
  have a := mass_nonneg s v.asIdeal
  have b := mass_nonneg t v.asIdeal
  have eq : mass 2 v.asIdeal = mass 1 v.asIdeal * mass 1 v.asIdeal := by
    unfold mass
    rw [← Real.rpow_add (norm_pos v)]
    congr 1
    norm_num
  rw [errorTerm,Real.norm_eq_abs,abs_of_nonneg (by positivity),eq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    ((sub_le_self _ b).trans h) d (mul_nonneg (by norm_num) (mass_nonneg _ _))

theorem error_summable (K : Type) [Field K] [NumberField K] (hs : 1 ≤ s) (st : s ≤ t) :
    Summable (errorTerm (K := K) s t) :=
  ((mass_primes K (show (1:ℝ) < 2 by norm_num)).mul_left 2).of_norm_bounded (error_bound hs st)

theorem estimate (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) (st : s ≤ t)
    (ns : twist χ s ≠ 0) (nt : twist χ t ≠ 0) :
    ‖twist χ s / twist χ t - 1 - primeSum χ s t‖ ≤
      (Z K s / Z K t - 1)^2 + residual K s t := by
  have left := (((factor_limit hz hs (hs.trans_le st) ns nt).sub_const 1).sub
    (prime_summable hz hs st).hasSum).norm
  have right := (((major_limit K hs (hs.trans_le st)).sub_const 1).pow 2).add
    (error_summable K hs.le st).hasSum
  refine le_of_tendsto_of_tendsto left right (Eventually.of_forall (fun S => ?_))
  exact approximate (fun v : Pl => mass s v.asIdeal) (fun v => mass t v.asIdeal)
    (fun v => χ v.asIdeal) S (fun _ => hz _) (fun _ => mass_nonneg _ _)
    (decreasing st) (fun v => (prime_le hs.le v).trans (Counting.prime_weight v))

end
end ACSP.PrimeSeries
