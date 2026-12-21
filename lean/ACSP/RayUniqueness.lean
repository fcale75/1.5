import ACSP.QuadraticPrimeBound
import ACSP.RayPoleBound

/-! # The pole of the quadratic zeta function rules out two independent characters -/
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

include R T in
theorem dependent (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    χ * ψ = 1 := by
  by_contra h
  obtain ⟨b,hb⟩ := R.prime_bound hχ
  obtain ⟨c,hc⟩ := T.prime_bound hψ
  obtain ⟨d,hd⟩ := (R.mul T).prime_bound h
  apply no_double_pole_near (K := E) (L := K)
    (b + c + d + 4 * primes K 2 + ∑' v, error S v)
  filter_upwards [self_mem_nhdsWithin,hb,hc,hd] with s hs x y z
  linarith only [R.global_bound T up unr hs,x,y,z]

end Ray

theorem norm_dependent (ns : ¬ IsSquare a)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (kc : globalNormSubgroup a ≤ χ.ker) (kp : globalNormSubgroup a ≤ ψ.ker) :
    χ * ψ = 1 := by
  have nd : a ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  have : Fact (∀ r : K, r^2 ≠ a+0*r) :=
    ⟨fun r e => ns ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  let L := QuadraticAlgebra K a 0
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := L)
    (eventually_cofinite.mp (good_norm_places nd))
  have good : GoodNormPlaces a S := fun _ hv => not_not.mp fun bad => hv (sub bad)
  have le := normRay.le_global good
  exact Ray.dependent ⟨fin,base,le.trans kc⟩ ⟨fin,base,le.trans kp⟩ up unr hχ hψ

end
end ACSP.PrimeSeries
