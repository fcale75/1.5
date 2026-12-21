import ACSP.PrimeSumEstimate

/-! # The pole contribution and the remainder from higher powers -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

def shift (a s : ℝ) := 1 + a*(s-1)

variable {a s : ℝ}

theorem shift_gt (ha : 1 < a) (hs : 1 < s) : s < shift a s := by
  unfold shift
  nlinarith

theorem shift_limit (ha : 1 < a) : Tendsto (shift a) (𝓝[>] 1) (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  have t : Tendsto (shift a) (𝓝 1) (𝓝 (shift a 1)) := by
    apply Continuous.tendsto
    unfold shift
    fun_prop
  rw [show shift a 1 = 1 by simp [shift]] at t
  refine ⟨t.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact lt_trans (show 1 < s from hs) (shift_gt ha hs)

theorem ratio_pole (K : Type) [Field K] [NumberField K] (ha : 1 < a) :
    Tendsto (fun s => Z K s / Z K (shift a s)) (𝓝[>] 1) (𝓝 a) := by
  have h := ((Z_pole K).const_mul a).div ((Z_pole K).comp (shift_limit ha)) (dedekindZeta_residue_ne_zero K)
  rw [mul_div_cancel_right₀ _ (dedekindZeta_residue_ne_zero K)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s-1 := sub_pos.mpr hs
  have pa : 0 < a := zero_lt_one.trans ha
  dsimp only [Pi.div_apply,Function.comp_apply,shift]
  rw [add_sub_cancel_left,← mul_assoc,mul_div_mul_left _ _ (mul_pos pa hs').ne']

theorem delta_limit (ha : 1 < a) (v : Pl) :
    Tendsto (fun s => delta s (shift a s) v) (𝓝[>] 1) (𝓝 0) := by
  have ct : Continuous (fun s => mass s v.asIdeal) := by
    unfold mass
    exact continuous_const.rpow continuous_id.neg (fun _ => Or.inl (norm_pos v).ne')
  have h := ct.continuousWithinAt (x := (1:ℝ)) (s := Set.Ioi 1)
  simpa only [Function.comp_def,sub_self] using! (show Tendsto _ _ _ from h.tendsto).sub
    (h.tendsto.comp (shift_limit ha))

theorem residual_limit (K : Type) [Field K] [NumberField K] (ha : 1 < a) :
    Tendsto (fun s => residual K s (shift a s)) (𝓝[>] 1) (𝓝 0) := by
  let f := fun s => errorTerm (K := K) s (shift a s)
  have lim (v : HeightOneSpectrum (𝓞 K)) : Tendsto (fun s => f s v) (𝓝[>] 1) (𝓝 0) := by
    have ct : Continuous (fun s => mass s v.asIdeal) := by
      unfold mass
      exact continuous_const.rpow continuous_id.neg (fun _ => Or.inl (norm_pos v).ne')
    have h := (ct.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using! (h.const_mul 2).mul (delta_limit ha v)
  have bound := (mass_primes K (show (1:ℝ) < 2 by norm_num)).mul_left 2
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) bound lim (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact error_bound (le_of_lt (show 1 < s from hs)) (shift_gt ha hs).le)
  simpa using! h

end
end ACSP.PrimeSeries
