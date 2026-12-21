import ACSP.QuadraticNormIndex

/-! # A degree-one prime gives a local square outside the exceptional set -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum TwoLines.PrimeGenerator
open SquareClasses
variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]
local notation "E" => QuadraticAlgebra F d 0
local notation "ι" => algebraMap F (E)
local notation "N" => QuadraticAlgebra.norm (R := F) (a := d) (b := 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 (E))
local instance : NumberField E := NumberField.of_module_finite F E
variable {S : Set (HeightOneSpectrum (𝓞 F))}

open Filter FiniteIdeles Hecke
open scoped NumberField.AdeleRing Classical
local notation "Ad" => 𝔸ᶠ[F]ˣ


attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem square_of_degree_one (unr : UnramifiedAway (E) S)
    (up : PrincipalAway (primesAbove (E) S)) (good : GoodNormPlaces d S)
    {v : Pl} (out : v ∉ S)
    {w : Pr} (over : w.under (𝓞 F) = v) (one : w.asIdeal.inertiaDeg (𝓞 F) = 1) :
    IsSquare (algebraMap F (v.adicCompletion F) d) := by
  have moved : conjugatePrime starRingAut w ≠ w := by
    intro e
    have := fixed_degree unr up out over e
    omega
  obtain ⟨x,hx,ordx,_⟩ := norm_at_moved unr up out over moved 1
  by_contra ns
  have mem : component v ((data F).δ x) ∈ binaryGroup (algebraMap F (v.adicCompletion F) d) :=
    (binary_class_mem _ _).mp (binary_map _ d ((binary_class_mem _ _).mpr hx))
  obtain ⟨u,e⟩ := binary_even_outside (good v out).1 (good v out).2 ns mem
  have h := congrArg Multiplicative.toAdd ((agrees v x).symm.trans e)
  rw [toAdd_pow] at h
  change ord v x = _ at h
  rw [ordx, two_smul] at h
  omega

end
end ACSP.QuadraticForms
