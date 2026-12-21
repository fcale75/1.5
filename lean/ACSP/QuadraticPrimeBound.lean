import ACSP.FourRayTerms
import ACSP.ResidueDegreeMass

/-! # Comparing the primes of a quadratic extension with four ray characters -/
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
variable {a : K} {χ ψ : 𝔸ᶠ[K]ˣ →* C2}
namespace Ray
variable (R : Ray a S χ) (T : Ray a S ψ)
variable [Fact (∀ r : K, r^2 ≠ a+0*r)]
local notation "E" => QuadraticAlgebra K a 0
local instance : NumberField E := NumberField.of_module_finite K E

def error (S : Set Pl) :=
  S.indicator (fun v => 4 * Counting.weight v.asIdeal)

theorem local_bound (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) {s : ℝ} (hs : 1 < s) (v : Pl) :
    2 * aboveMass K (E) s v ≤ R.four T s v + 4 * mass 2 v.asIdeal + error S v := by
  have pos := R.four_nonneg T s v
  have p := mass_nonneg 2 v.asIdeal
  have ep : 0 ≤ error S v := by
    unfold error
    exact Set.indicator_nonneg (fun u _ => by unfold Counting.weight; positivity) v
  refine above_bound v s _ (by linarith) ?_ (QuadraticAlgebra.finrank_eq_two a 0)
  intro w over
  have f := w.asIdeal.inertiaDeg_pos (𝓞 K)
  have le : mass s w.asIdeal ≤ mass s v.asIdeal := by
    simpa using mass_above_le hs.le over (n := 1) f
  by_cases h : v ∈ S
  · rw [error,Set.indicator_of_mem h]
    linarith only [pos,p,le,prime_le hs.le v]
  by_cases deg : w.asIdeal.inertiaDeg (𝓞 K) = 1
  · obtain ⟨π,hπ⟩ := exists_idele_uniformizer v
    rw [R.four_eq T s h hπ (normRay.degree_one up unr h over deg hπ.1)]
    linarith only [p,le,ep]
  have b := mass_above_le hs.le over (n := 2) (by omega)
  have c := decreasing (s := 2) (t := (↑(2:ℕ):ℝ)*s) (by push_cast; linarith) v
  linarith only [pos,ep,b.trans c]

theorem global_bound (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) {s : ℝ} (hs : 1 < s) :
    2 * primes (E) s ≤ primes K s + primePart R.coeff s + primePart T.coeff s +
      primePart (R.mul T).coeff s + 4 * primes K 2 + ∑' v, error S v := by
  have su : Summable (error S) := summable_of_ne_finset_zero (s := R.fin.toFinset)
    (fun v hv => Set.indicator_of_notMem (fun h => hv (R.fin.mem_toFinset.mpr h)) _)
  have lo := (above_sum K (E) hs).mul_left (2:ℝ)
  have hi := ((R.four_sum T hs).add
    ((mass_primes K (show (1:ℝ) < 2 by norm_num)).hasSum.mul_left (4:ℝ))).add su.hasSum
  exact hasSum_le (R.local_bound T up unr hs) lo hi

end Ray

end
end ACSP.PrimeSeries
