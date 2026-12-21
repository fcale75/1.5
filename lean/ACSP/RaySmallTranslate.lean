import ACSP.RayLocalSize

/-! # One integral modulus preserves the square classes at every exceptional place -/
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
open Hermitian Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
local notation "d" => Module.finrank ℚ K

namespace Ray

theorem small_multiple (v : Pl) (ε : ℝ) (pos : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ y : 𝓞 K, (m : 𝓞 K) ∣ y → ‖(ιᵥ v) (y:K)‖ < ε := by
  have small : ‖(below v : Kᵥ v)‖ < 1 := by
    have h := (FinitePlace.norm_lt_one_iff_mem K v _).mpr (below_mem v)
    change ‖(ιᵥ v) (algebraMap (𝓞 K) K (below v : 𝓞 K))‖ < 1 at h
    rwa [map_natCast,map_natCast] at h
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).eventually
    (Metric.ball_mem_nhds _ pos)).exists
  rw [dist_zero_right] at hn
  refine ⟨(below v)^n,pow_pos (below_prime v).pos n,?_⟩
  rintro _ ⟨z,rfl⟩
  have le : ‖(ιᵥ v) (z:K)‖ ≤ 1 := by
    exact Valued.toNormedField.norm_le_one_iff.mpr
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K) z).property
  change ‖(ιᵥ v) (algebraMap (𝓞 K) K _)‖ < ε
  rw [map_mul,map_natCast,map_mul,map_natCast,Nat.cast_pow,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) le).trans_lt hn

theorem close_ratio {L : Type} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [CharZero L] {x y : L} (sm : ‖y‖ < min 1 (‖(2:L)‖^2) * ‖x‖) :
    ‖x+y‖ = ‖x‖ ∧ IsSquare ((x+y)/x) := by
  have lt := sm.trans_le (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
  have px := (norm_nonneg y).trans_lt lt
  refine ⟨by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne',
    max_eq_left lt.le],?_⟩
  have h : ‖-(y/x)‖ < ‖(2:L)‖^2 := by
    rw [norm_neg,norm_div,div_lt_iff₀ px]
    exact sm.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) px.le)
  obtain ⟨u,e⟩ := OddDivision.large_trace h
  refine (isSquare_iff_exists_sq _).mpr ⟨1-u,?_⟩
  rw [add_div,div_self (norm_pos_iff.mp px)]
  linear_combination e

theorem local_modulus (A : A₀) {v : Pl} (hv : v ∈ S) :
    ∃ m : ℕ, 0 < m ∧ ∀ x y : 𝓞 K, x ∈ A.val → x ≠ 0 → Away S (idealOf A x) →
      (m : 𝓞 K) ∣ y →
      ‖(ιᵥ v) ((x+y : 𝓞 K) : K)‖ = ‖(ιᵥ v) (x:K)‖ ∧
      IsSquare ((ιᵥ v) ((x+y : 𝓞 K) : K) / (ιᵥ v) (x:K)) := by
  obtain ⟨c,hc,eq⟩ := local_size A hv
  obtain ⟨m,hm,sm⟩ := small_multiple v (min 1 (‖(2:Kᵥ v)‖^2) * c) (mul_pos (lt_min one_pos (pow_pos (norm_pos_iff.mpr two_ne_zero) 2)) hc)
  refine ⟨m,hm,fun x y hx nx ax dy => ?_⟩
  rw [show ((x+y : 𝓞 K) : K) = (x:K) + (y:K) from rfl,map_add]
  apply close_ratio
  rw [eq x hx nx ax]
  exact sm y dy

end Ray

end
end ACSP.PrimeSeries
