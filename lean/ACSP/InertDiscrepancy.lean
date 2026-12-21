import ACSP.RayNontrivialPrimes
import ACSP.OddUnitProduct

/-! # Counting nonsplit primes where the norm character is trivial -/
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

def missed (a : K) (χ : Ad →* C2) (π : Pl → Ad) : Set Pl :=
  {v | χ (π v) = 1 ∧ ¬ IsSquare ((ιᵥ v) a)}

namespace Ray
variable (R : Ray a S χ)
variable [Fact (∀ r : K, r^2 ≠ a+0*r)]
local notation "E" => QuadraticAlgebra K a 0
local instance : NumberField E := NumberField.of_module_finite K E

include hπ in
theorem missed_bound (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) (good : GoodNormPlaces a S)
    {s : ℝ} (hs : 1 < s) (v : Pl) :
    aboveMass K (E) s v + portion (missed a χ π) s v ≤
      mass s v.asIdeal + weighted R.coeff s v + 2 * mass 2 v.asIdeal + error S v := by
  have pos := mass_nonneg s v.asIdeal
  have p := mass_nonneg 2 v.asIdeal
  have ep : 0 ≤ error S v :=
    Set.indicator_nonneg (fun u _ => by unfold Counting.weight; positivity) v
  have wm : -mass s v.asIdeal ≤ weighted R.coeff s v := by
    have re := (abs_le.mp ((Complex.abs_re_le_norm _).trans (R.coeff_bound v.asIdeal))).1
    simpa [weighted] using mul_le_mul_of_nonneg_right re pos
  have sub : portion (missed a χ π) s v ≤ mass s v.asIdeal := by
    by_cases h : v ∈ missed a χ π <;> simp [portion,h,pos]
  rw [← le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  have trick (hv : v ∈ missed a χ π) (out : v ∉ S) :
      weighted R.coeff s v = mass s v.asIdeal := by
    rw [weighted,R.coeff_prime out (hπ v),hv.1,map_one]
    simp
  refine above_bound v s _ ?_ ?_ (QuadraticAlgebra.finrank_eq_two a 0)
  · by_cases h : v ∈ S
    · rw [weighted,R.coeff_bad h,Complex.zero_re,zero_mul]
      linarith
    by_cases hv : v ∈ missed a χ π
    · rw [trick hv h]
      linarith
    rw [show portion (missed a χ π) s v = 0 from Set.indicator_of_notMem hv _]
    linarith
  intro w over
  have f := w.asIdeal.inertiaDeg_pos (𝓞 K)
  have le : mass s w.asIdeal ≤ mass s v.asIdeal := by
    simpa using mass_above_le hs.le over (n := 1) f
  by_cases h : v ∈ S
  · rw [error,Set.indicator_of_mem h]
    linarith only [pos,p,le,wm,sub,prime_le hs.le v]
  by_cases deg : w.asIdeal.inertiaDeg (𝓞 K) = 1
  · have sq := square_of_degree_one unr up good h over deg
    have notmem : v ∉ missed a χ π := fun m => m.2 sq
    have val : χ (π v) = 1 := R.ker (normRay.degree_one up unr h over deg (hπ v).1)
    rw [weighted,R.coeff_prime h (hπ v),val,map_one,Int.cast_one,Complex.one_re,
      show portion (missed a χ π) s v = 0 from Set.indicator_of_notMem notmem _]
    linarith
  have b := mass_above_le hs.le over (n := 2) (by omega)
  have c := decreasing (s := 2) (t := (↑(2:ℕ):ℝ)*s) (by push_cast; linarith) v
  by_cases hv : v ∈ missed a χ π
  · rw [trick hv h]
    linarith only [pos,sub,ep,b.trans c]
  rw [show portion (missed a χ π) s v = 0 from Set.indicator_of_notMem hv _]
  linarith only [wm,ep,b.trans c]

end Ray

end
end ACSP.PrimeSeries
