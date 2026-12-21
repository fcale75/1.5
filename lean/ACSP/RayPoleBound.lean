import ACSP.RayLatticeLimit
import ACSP.SplitZetaPole

/-! # A bounded twist gives an upper bound on the prime sum near one -/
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
variable {L : Type} [Field L] [NumberField L]

theorem Ray.prime_bound {a : K} {χ : Ad →* C2} (R : Ray a S χ) (ne : χ ≠ 1) :
    ∃ B : ℝ, ∀ᶠ s in 𝓝[>] 1, primePart R.coeff s ≤ B := by
  obtain ⟨z,h⟩ := R.limit ne
  refine ⟨exp (primes K 2) * (‖z‖ + 1),?_⟩
  filter_upwards [self_mem_nhdsWithin,h.norm.eventually (gt_mem_nhds
    (show ‖z‖ < ‖z‖ + 1 by linarith))] with s hs b
  have le := (twist_lower R.coeff_bound hs).trans
    (mul_le_mul_of_nonneg_left b.le (exp_pos _).le)
  linarith only [add_one_le_exp (primePart R.coeff s),le]

theorem no_double_pole_near (B : ℝ)
    (bound : ∀ᶠ s in 𝓝[>] 1, 2 * primes K s ≤ B + primes L s) : False := by
  let C := exp (B + 4*primes K 2) * exp (primes L 2)
  have limit := ((Z_pole L).const_mul C).mul
    ((show Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).sub_const 1)
  have le : dedekindZeta_residue K ^ 2 ≤ C * dedekindZeta_residue L * (1-1) := by
    apply le_of_tendsto_of_tendsto ((Z_pole K).pow 2) limit
    filter_upwards [self_mem_nhdsWithin,bound] with s hs bs
    have upper : Z K s ^ 2 ≤ C * Z L s := by
      refine (pow_le_pow_left₀ (Z_pos K hs).le (zeta_upper K hs) 2).trans ?_
      unfold C
      rw [mul_assoc,← Real.exp_nat_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (zeta_lower L hs) (exp_pos _).le)
      rw [← exp_add,exp_le_exp]
      push_cast
      linarith [bs]
    change ((s-1)*Z K s)^2 ≤ C*((s-1)*Z L s)*(s-1)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left upper (sq_nonneg (s-1))).trans_eq (by ring)
  rw [sub_self,mul_zero] at le
  exact (pow_pos (dedekindZeta_residue_pos K) 2).not_ge le

end
end ACSP.PrimeSeries
