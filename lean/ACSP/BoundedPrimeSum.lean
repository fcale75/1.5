import ACSP.PrimeFieldComparison
import ACSP.QuadraticNormIndex

/-! # Sets of primes of bounded total weight as s tends to one -/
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

def portion (S : Set Pl) (s : ℝ) := S.indicator (fun v => mass s v.asIdeal)

def BoundedPrimeSum (S : Set Pl) : Prop :=
  ∃ B : ℝ, ∀ᶠ s in 𝓝[>] 1, (∑' v, portion S s v) ≤ B

theorem portion_nonneg (S : Set Pl) (s : ℝ) (v : Pl) : 0 ≤ portion S s v :=
  Set.indicator_nonneg (fun _ _ => mass_nonneg _ _) v

theorem portion_sum (S : Set Pl) {s : ℝ} (hs : 1 < s) : Summable (portion S s) :=
  (mass_primes K hs).indicator S

namespace BoundedPrimeSum
variable {T : Set (HeightOneSpectrum (𝓞 K))}

theorem mono (h : BoundedPrimeSum T) (sub : S ⊆ T) : BoundedPrimeSum S := by
  obtain ⟨B,bd⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [self_mem_nhdsWithin,bd] with s hs b
  refine le_trans (Summable.tsum_le_tsum ?_ (portion_sum S hs) (portion_sum T hs)) b
  intro v
  by_cases hv : v ∈ S
  · simp [portion,hv,sub hv]
  rw [show portion S s v = 0 from Set.indicator_of_notMem hv _]
  exact portion_nonneg _ _ _

theorem union (h : BoundedPrimeSum S) (g : BoundedPrimeSum T) : BoundedPrimeSum (S ∪ T) := by
  obtain ⟨B,bd⟩ := h
  obtain ⟨C,cd⟩ := g
  refine ⟨B+C,?_⟩
  filter_upwards [self_mem_nhdsWithin,bd,cd] with s hs b c
  refine le_trans (hasSum_le ?_ (portion_sum _ hs).hasSum
    ((portion_sum S hs).hasSum.add (portion_sum T hs).hasSum)) (add_le_add b c)
  intro v
  by_cases hv : v ∈ S
  · simpa [portion,hv] using (portion_nonneg T s v)
  by_cases ht : v ∈ T <;> simp [portion,hv,ht]

theorem of_finite (fin : S.Finite) : BoundedPrimeSum S := by
  have su : Summable (portion S 1) := summable_of_ne_finset_zero (s := fin.toFinset)
    (fun v hv => Set.indicator_of_notMem (fun h => hv (fin.mem_toFinset.mpr h)) _)
  refine ⟨∑' v, portion S 1 v,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine Summable.tsum_le_tsum ?_ (portion_sum S hs) su
  intro v
  by_cases h : v ∈ S
  · simpa [portion,h] using decreasing (show 1 ≤ s from le_of_lt hs) v
  simp [portion,h]

end BoundedPrimeSum

end
end ACSP.PrimeSeries
