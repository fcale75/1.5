import ACSP.RayPoleBound

/-! # The difference of two number field prime sums is bounded near one -/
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

open Real

theorem prime_difference_bound (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] :
    ∃ B : ℝ, ∀ᶠ s in 𝓝[>] 1, primes K s ≤ primes L s + B := by
  let C := dedekindZeta_residue K / dedekindZeta_residue L + 1
  have pc : 0 < C := add_pos (div_pos (dedekindZeta_residue_pos K)
    (dedekindZeta_residue_pos L)) one_pos
  have lim := (Z_pole K).div (Z_pole L) (dedekindZeta_residue_pos L).ne'
  refine ⟨primes K 2 + log C + 2 * primes L 2,?_⟩
  filter_upwards [self_mem_nhdsWithin,lim.eventually (gt_mem_nhds
    (show dedekindZeta_residue K / dedekindZeta_residue L < C from
      lt_add_one _))] with s hs h
  change 1 < s at hs
  change (s-1)*Z K s / ((s-1)*Z L s) < C at h
  rw [mul_div_mul_left _ _ (sub_pos.mpr hs).ne',div_lt_iff₀ (Z_pos L hs)] at h
  have e := (zeta_lower K hs).trans
    (mul_le_mul_of_nonneg_left (h.le.trans (mul_le_mul_of_nonneg_left (zeta_upper L hs) pc.le))
      (exp_pos _).le)
  rw [← exp_log pc,← exp_add,← exp_add,exp_le_exp] at e
  linarith only [e]

end
end ACSP.PrimeSeries
