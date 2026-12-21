import ACSP.NormPatternOmit

/-! # A totally positive element which is a norm at all finite places is a norm -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

attribute [local instance] Hermitian.PrimeTopology.charZero

theorem norm_everywhere
    {d x : F} (nd : d ≠ 0) (nx : x ≠ 0) (pos : Positive x)
    (loc : ∀ v : Pl, ∃ r s : K v, r^2 - (ιv v) d * s^2 = (ιv v) x) :
    ∃ r s : F, r^2 - d*s^2 = x := by
  by_cases sq : IsSquare d
  · exact hyperbolic_binary nd sq x
  obtain ⟨χ,_,ne,ker⟩ := norm_character sq
  obtain ⟨p,_,_,_,ns,_,⟨π,hπ⟩,hit⟩ := inert_detection sq ker ne Set.finite_empty
  have : Fact (∀ r : F, r^2 ≠ d+0*r) :=
    ⟨fun r e => sq ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  let E := QuadraticAlgebra F d 0
  have : NumberField E := NumberField.of_module_finite F E
  let u := Units.mk0 x nx
  obtain ⟨R,fr,signs⟩ := signs_away (F := F)
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := E)
    ((fr.union ((eventually_cofinite.mp (ord_support u)).union
      (eventually_cofinite.mp (good_norm_places nd)))).insert p)
  have good : GoodNormPlaces d S := fun _ hv => not_not.mp fun bad =>
    hv (sub (Or.inr (Or.inr (Or.inr bad))))
  have h : p ∈ nonsplit d S := ⟨sub (Set.mem_insert _ _),ns⟩
  have sg := signs S (fun _ hr => sub (Or.inr (Or.inl hr)))
  have mem : u ∈ sUnits S := (sUnits_iff _ _).mpr fun v hv => not_not.mp fun bad =>
    hv (sub (Or.inr (Or.inr (Or.inl bad))))
  have eq : normRay d S = χ.ker := by
    apply le_antisymm
    · rw [← globalNormSubgroup.kernel sq ne ker]
      exact normRay.le_global good
    rw [← globalNormSubgroup.kernel sq ne ker]
    exact normRay.everywhere base good up unr
  have approx := normRay.approximation fin sg eq h.1 hπ.1 (hit π hπ)
  exact norm_of_approximation fin base up unr h approx ⟨u,mem⟩ pos (fun v _ => loc v)

end
end ACSP.QuadraticForms
