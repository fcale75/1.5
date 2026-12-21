import ACSP.IdealEulerBounds

/-! # Bounding the pole from the first prime terms alone -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open Real
variable {s : ℝ} {χ : Ideal (𝓞 K) →* ℂ}

theorem twist_ne_zero (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) : twist χ s ≠ 0 := by
  let f := fun I => χ I * (mass s I : ℂ)
  have su : Summable f := (summable K hs).of_norm_bounded fun I => by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg s I)]
    exact mul_le_of_le_one_left (mass_nonneg _ _) (hz I)
  have mul (I J) : f (I*J) = f I * f J := by
    simp only [f,map_mul,mass_mul,Complex.ofReal_mul]
    ring
  have h := euler su mul (by simp [f,mass,← Ideal.one_eq_top])
    (by simp [f,mass,Real.zero_rpow (show -s ≠ 0 by linarith)])
  intro bad
  change (∑' I, f I) = 0 at bad
  simp only [bad,mul_zero] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

theorem twist_lower (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) :
    exp (primePart χ s) ≤ exp (primes K 2) * ‖twist χ s‖ := by
  have nz := twist_ne_zero hz hs
  have h := (finite_euler hz hs nz).norm
  have sum := Filter.Tendsto.rexp (Filter.Tendsto.sub
    (mass_primes K (show (1:ℝ) < 2 by norm_num)).hasSum (weighted_sum hz hs).hasSum)
  have bound : ‖(twist χ s)⁻¹‖ ≤ exp (primes K 2 - primePart χ s) := by
    apply le_of_tendsto_of_tendsto h sum
    apply Eventually.of_forall
    intro S
    change ‖∏ v ∈ S, (1 - χ v.asIdeal * (mass s v.asIdeal : ℂ))‖ ≤
      exp ((∑ v ∈ S, mass 2 v.asIdeal) - ∑ v ∈ S, weighted χ s v)
    rw [norm_prod,← Finset.sum_sub_distrib,exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ =>
      upper_factor (hz _) (square_mass hs.le v))
  rw [norm_inv,← one_div,exp_sub,div_le_div_iff₀ (norm_pos_iff.mpr nz) (exp_pos _),one_mul] at bound
  exact bound

theorem zeta_upper (K : Type) [Field K] [NumberField K] (hs : 1 < s) :
    Z K s ≤ exp (primes K s + 2 * primes K 2) := by
  have nz : twist (1 : Ideal (𝓞 K) →* ℂ) s ≠ 0 := by
    rw [twist_trivial]
    exact_mod_cast (Z_pos K hs).ne'
  have h := (finite_euler (fun I => by simp) hs nz).norm
  have sum := Filter.Tendsto.rexp (Filter.Tendsto.add (mass_primes K hs).hasSum
    ((mass_primes K (show (1:ℝ) < 2 by norm_num)).hasSum.const_mul 2))
  have le : 1 ≤ ‖(twist (1 : Ideal (𝓞 K) →* ℂ) s)⁻¹‖ * exp (primes K s + 2 * primes K 2) := by
    apply ge_of_tendsto (h.mul sum)
    apply Eventually.of_forall
    intro S
    change 1 ≤ ‖∏ v ∈ S, (1 - (1 : Ideal (𝓞 K) →* ℂ) v.asIdeal * ↑(mass s v.asIdeal))‖ *
      exp ((∑ v ∈ S, mass s v.asIdeal) + 2 * ∑ v ∈ S, mass 2 v.asIdeal)
    rw [norm_prod,Finset.mul_sum,← Finset.sum_add_distrib,exp_sum,← Finset.prod_mul_distrib]
    apply Finset.one_le_prod₀
    intro v _
    have sm := (prime_le hs.le v).trans (Counting.prime_weight v)
    rw [MonoidHom.one_apply,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1 - mass s v.asIdeal by linarith)]
    exact lower_factor sm (square_mass hs.le v)
  rw [twist_trivial,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Z_pos K hs),
    inv_mul_eq_div,one_le_div (Z_pos K hs)] at le
  exact le

end
end ACSP.PrimeSeries
