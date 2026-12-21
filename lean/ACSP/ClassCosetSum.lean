import ACSP.IdealCosetSum

/-! # Class differences as finite sums of translated lattice differences -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

open Arithmetic.FiniteIsometries

theorem idealOf_divisible (A : A₀) (v : Pl) (gt : A.val.absNorm < below v)
    {x : 𝓞 K} (hx : x ∈ A.val) : v.asIdeal ∣ idealOf A x ↔ x ∈ v.asIdeal := by
  have ne : ¬ v.asIdeal ∣ A.val := by
    intro h
    exact nonzero_mod v (Ideal.absNorm_pos_of_nonZeroDivisors A) gt
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.dvd_iff_le.mp h A.val.absNorm_mem))
  rw [← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,← idealOf_mul A hx,
    (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_mul]
  exact (or_iff_right ne).symm

namespace UnitWeight
variable (W : UnitWeight K) (A : (Ideal (𝓞 K))⁰) (χ : Ideal (𝓞 K) →* ℂ)
    (v : HeightOneSpectrum (𝓞 K))

def lattice (s : ℝ) := W.term A (idealTerm χ s)

theorem lattice_summable (hz : ∀ I, ‖χ I‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    Summable (W.lattice A χ s) :=
  (W.sum A (idealTerm_sum hz hs)
    (by simp [idealTerm,mass,Real.zero_rpow (show -s ≠ 0 by linarith)])).summable

theorem term_offset (gt : A.val.absNorm < below v) {s : ℝ} (hs : 1 < s) (x : 𝓞 K) :
    W.term A (differenceTerm χ v.asIdeal s) x =
    offset v.asIdeal (W.lattice A χ s) x := by
  unfold offset lattice term differenceTerm
  rw [Set.indicator_apply,Set.indicator_apply]
  by_cases hx : x ∈ A.val
  · simp only [Set.mem_ofPred_eq,idealOf_divisible A v gt hx,SetLike.mem_coe]
    split <;> ring
  · simp [idealOf,dite_eq_right hx,idealTerm,mass,Real.zero_rpow (show -s ≠ 0 by linarith)]

theorem class_coset (hz : ∀ I, ‖χ I‖ ≤ 1) (gt : A.val.absNorm < below v)
    [Fintype (𝓞 K ⧸ v.asIdeal)] (r : 𝓞 K ⧸ v.asIdeal → 𝓞 K)
    (hr : ∀ a, Ideal.Quotient.mk v.asIdeal (r a) = a) {s : ℝ} (hs : 1 < s) :
    classDifference A χ v.asIdeal s =
      ∑ a : 𝓞 K ⧸ v.asIdeal, ∑' x : v.asIdeal, paired v.asIdeal (W.lattice A χ s) (r a) x := by
  rw [classDifference_eq W A hz _ hs,← coset_sum v.asIdeal r hr (W.lattice_summable A χ hz hs)]
  exact tsum_congr (W.term_offset A χ v gt hs)

end UnitWeight

end
end ACSP.PrimeSeries
