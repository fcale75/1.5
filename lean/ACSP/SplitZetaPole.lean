import ACSP.SplitPrimeMass

/-! # The zeta pole precludes complete splitting outside a finite set -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)
open Real

theorem double_prime_bound (degree : 1 < Module.finrank K L)
    (split : ∀ᶠ v : Pl in cofinite, ∀ w : Pr, w.under (𝓞 K) = v →
      w.asIdeal.inertiaDeg (𝓞 K) = 1) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → 2 * primes K s ≤ B + primes L s := by
  let S := {v : Pl | ∀ w : Pr, w.under (𝓞 K) = v → w.asIdeal.inertiaDeg (𝓞 K) = 1} ∩
    {v : Pl | ∀ w : Pr, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1}
  have fin : Sᶜ.Finite := inter_mem split (unramified_under K L)
  let bad := Sᶜ.indicator (fun v => 2 * Counting.weight v.asIdeal)
  have su : Summable bad := summable_of_ne_finset_zero (s := fin.toFinset)
    (fun v hv => Set.indicator_of_notMem (fun h => hv (fin.mem_toFinset.mpr h)) _)
  refine ⟨∑' v, bad v,fun s hs => ?_⟩
  have lo := (mass_primes K hs).hasSum.mul_left (2:ℝ)
  have hi := su.hasSum.add (above_sum K L hs)
  apply hasSum_le _ lo hi
  intro v
  change 2 * mass s v.asIdeal ≤ bad v + aboveMass K L s v
  by_cases h : v ∈ S
  · rw [show bad v = 0 from Set.indicator_of_notMem (not_not.mpr h) _,
      zero_add,split_mass v s h.2 h.1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree : (2:ℝ) ≤ Module.finrank K L)
      (mass_nonneg _ _)
  rw [show bad v = _ from Set.indicator_of_mem (show v ∈ Sᶜ from h)
    (fun v => 2 * Counting.weight v.asIdeal)]
  exact le_add_of_le_of_nonneg (by gcongr; exact prime_le hs.le v)
    (tsum_nonneg fun w => mass_nonneg _ _)

theorem zeta_lower (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    exp (primes K s) ≤ exp (primes K 2) * Z K s := by
  have h := twist_lower (K := K) (χ := 1) (fun I => by simp) hs
  rw [twist_trivial,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Z_pos K hs)] at h
  simpa [primePart,weighted,primes] using h

omit [Algebra K L] in
theorem no_double_pole (B : ℝ)
    (bound : ∀ s : ℝ, 1 < s → 2 * primes K s ≤ B + primes L s) : False := by
  let C := exp (B + 4*primes K 2) * exp (primes L 2)
  have limit := ((Z_pole L).const_mul C).mul
    ((show Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).sub_const 1)
  have le : dedekindZeta_residue K ^ 2 ≤ C * dedekindZeta_residue L * (1-1) := by
    apply le_of_tendsto_of_tendsto ((Z_pole K).pow 2) limit
    filter_upwards [self_mem_nhdsWithin] with s hs
    have upper : Z K s ^ 2 ≤ C * Z L s := by
      refine (pow_le_pow_left₀ (Z_pos K hs).le (zeta_upper K hs) 2).trans ?_
      unfold C
      rw [mul_assoc,← Real.exp_nat_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (zeta_lower L hs) (exp_pos _).le)
      rw [← exp_add,exp_le_exp]
      push_cast
      linarith [bound s hs]
    change ((s-1)*Z K s)^2 ≤ C*((s-1)*Z L s)*(s-1)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left upper (sq_nonneg (s-1))).trans_eq (by ring)
  rw [sub_self,mul_zero] at le
  exact (pow_pos (dedekindZeta_residue_pos K) 2).not_ge le

theorem cannot_split (degree : 1 < Module.finrank K L) :
    ¬ ∀ᶠ v : Pl in cofinite, ∀ w : Pr, w.under (𝓞 K) = v →
      w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  intro split
  obtain ⟨B,h⟩ := double_prime_bound degree split
  exact no_double_pole B h

end
end ACSP.PrimeSeries
