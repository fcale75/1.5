import ACSP.InertDiscrepancy

/-! # The exceptional nonsplit primes have bounded prime sum -/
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
variable {a : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
    {π : HeightOneSpectrum (𝓞 K) → 𝔸ᶠ[K]ˣ}
    (hπ : ∀ v, Uniformizer v (π v))

namespace Ray
variable (R : Ray a S χ)
variable [Fact (∀ r : K, r^2 ≠ a+0*r)]
local notation "E" => QuadraticAlgebra K a 0
local instance : NumberField E := NumberField.of_module_finite K E

include hπ R in
theorem missed_primes (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) (good : GoodNormPlaces a S) (ne : χ ≠ 1) :
    BoundedPrimeSum (missed a χ π) := by
  have su : Summable (error S) := summable_of_ne_finset_zero (s := R.fin.toFinset)
    (fun v hv => Set.indicator_of_notMem (fun h => hv (R.fin.mem_toFinset.mpr h)) _)
  obtain ⟨B,b⟩ := prime_difference_bound K (E)
  obtain ⟨C,c⟩ := R.prime_bound ne
  refine ⟨B+C+2*primes K 2+∑' v, error S v,?_⟩
  filter_upwards [self_mem_nhdsWithin,b,c] with s hs bs cs
  have lo := (above_sum K (E) hs).add (portion_sum (missed a χ π) hs).hasSum
  have hi := (((mass_primes K hs).hasSum.add (weighted_sum R.coeff_bound hs).hasSum).add
    ((mass_primes K (show (1:ℝ) < 2 by norm_num)).hasSum.mul_left (2:ℝ))).add su.hasSum
  have le : primes (E) s + (∑' v, portion (missed a χ π) s v) ≤
      primes K s + primePart R.coeff s + 2*primes K 2 + ∑' v, error S v :=
    hasSum_le (R.missed_bound hπ up unr good hs) lo hi
  linarith only [le,bs,cs]

end Ray

include hπ in
theorem norm_discrepancy (ns : ¬ IsSquare a)
    (ne : χ ≠ 1) (ker : globalNormSubgroup a ≤ χ.ker) :
    BoundedPrimeSum (missed a χ π) := by
  have nd : a ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  have : Fact (∀ r : K, r^2 ≠ a+0*r) :=
    ⟨fun r e => ns ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  let L := QuadraticAlgebra K a 0
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := L)
    (eventually_cofinite.mp (good_norm_places nd))
  have good : GoodNormPlaces a S := fun _ hv => not_not.mp fun bad => hv (sub bad)
  have R : Ray a S χ := ⟨fin,base,(normRay.le_global good).trans ker⟩
  exact R.missed_primes hπ up unr good ne

include hπ in
theorem norm_negative (ns : ¬ IsSquare a)
    (ne : χ ≠ 1) (ker : globalNormSubgroup a ≤ χ.ker) :
    ¬ BoundedPrimeSum {v | χ (π v) ≠ 1} := by
  obtain ⟨S,fin,pr,good,_⟩ := globalNormSubgroup.finite_level ns
  have R : Ray a S χ := ⟨fin,pr,(normRay.le_global good).trans ker⟩
  exact R.negative_primes hπ ne

end
end ACSP.PrimeSeries
