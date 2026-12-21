import ACSP.QuadraticUniformizer
import ACSP.DegreeOneExistence
import ACSP.RootSign

/-! # Quadratic reciprocity for finite ideles of a number field -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles Hecke LocalGroups TwoLines
open LocalQuaternion LocalInertia IsUltrametricDist
open scoped NumberField.AdeleRing Classical
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] {q : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" => q.adicCompletion F
variable {P : FrobeniusPlaces F} {a : Fˣ} {η : Galois F →* C2} {χ : 𝔸ᶠ[F]ˣ →* C2}
local notation "j" => algebraMap F K

theorem quadratic_artin (ar : P.arithmetic) (χ : Ad →* C2) (lc : IsLocallyConstant χ)
    (pos : ∀ a ∈ positiveElements F, χ ((data F).δ a) = 1) :
    ∃ η : Galois F →* C2, IsLocallyConstant η ∧
      (∀ w : Pl, η '' (P.inertiaGroup w : Set (Galois F)) =
        χ '' {z | Supported w z ∧ z ∈ (integral F).units}) ∧
      ∀ w : Pl, ∃ x, Uniformizer w x ∧ η (P.frob w) = χ x := by
  by_cases ne : χ = 1
  · subst χ
    refine ⟨1,IsLocallyConstant.const 1,fun w => ?_,fun w => ?_⟩
    · exact same_sign_images 1 1 (P.inertiaGroup w).one_mem (one_supported w)
        ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    obtain ⟨x,hx⟩ := exists_idele_uniformizer w
    exact ⟨x,hx,rfl⟩
  obtain ⟨d,ns,eq,_⟩ := quadratic_classification lc pos ne
  let a := Units.mk0 d (show d ≠ 0 from fun e => ns (e.symm ▸ IsSquare.zero))
  obtain ⟨η,root,cont⟩ := sign_of_square (Ω := AlgebraicClosure F) a
  refine ⟨η,cont,fun w => ?_,norm_frobenius ar root ns ne eq.le⟩
  exact same_sign_images η χ (P.inertiaGroup w).one_mem (one_supported w)
    (norm_inertia ar root ns ne eq.le w)

/-- The quadratic reciprocity data used for the auxiliary prime. -/
def quadraticReciprocity (F : Type) [Field F] [NumberField F] : Reciprocity F where
  toFrobeniusPlaces := arithmeticPrimes F
  inertia := (arithmeticPrimes F).inertiaGroup
  wild := (arithmeticPrimes F).wildGroup
  closed := (arithmeticPrimes F).wild_closed
  powers := (arithmeticPrimes F).wild_powers
  artin χ lc tr := quadratic_artin (P := arithmeticPrimes F)
    (Progression.primes_arithmetic prime_progressions) χ lc (fun a _ => tr a)

open Arithmetic.FiniteIsometries.AtOdd

theorem quadratic_galois (F : Type) [Field F] [NumberField F] :
    GaloisInput (quadraticReciprocity F) :=
  ⟨inertia_input _ (fun _ => rfl) (Progression.primes_arithmetic prime_progressions),
    degree_one_dense F⟩

end
end ACSP.QuadraticForms
