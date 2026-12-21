import ACSP.NormPatternOmit
import ACSP.NormDetects

/-! # One arbitrary nonsplit finite place may be omitted from the norm criterion -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιᵥ" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))}
 {q : HeightOneSpectrum (𝓞 F)}
open LocalGroups TwoLines

variable {d : F}

theorem norm_away_one (nq : ¬ IsSquare ((ιᵥ q) d)) (a : Fˣ)
    (pos : a ∈ positiveAtComplex d)
    (loc : ∀ v : Pl, v ≠ q → localization v a ∈ binaryGroup ((ιᵥ v) d)) :
    a ∈ binaryGroup d := by
  have ns : ¬ IsSquare d := fun h => nq (h.map (ιᵥ q))
  have nd : d ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  obtain ⟨χ,_,ne,ker⟩ := norm_character ns
  obtain ⟨x,hx⟩ := norm_detects ns ker ne nq
  have : Fact (∀ r : F, r^2 ≠ d+0*r) :=
    ⟨fun r e => ns ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  let E := QuadraticAlgebra F d 0
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨R,fr,signs⟩ := signs_away (F := F)
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := E)
    ((fr.union ((eventually_cofinite.mp (ord_support a)).union
      (eventually_cofinite.mp (good_norm_places nd)))).insert q)
  have good : GoodNormPlaces d S := fun _ hv => not_not.mp fun bad =>
    hv (sub (Or.inr (Or.inr (Or.inr bad))))
  have h : q ∈ nonsplit d S := ⟨sub (Set.mem_insert _ _),nq⟩
  have sg := signs S (fun _ hr => sub (Or.inr (Or.inl hr)))
  have mem : a ∈ sUnits S := (sUnits_iff _ _).mpr fun v hv => not_not.mp fun bad =>
    hv (sub (Or.inr (Or.inr (Or.inl bad))))
  have eq : normRay d S = χ.ker := by
    rw [← globalNormSubgroup.kernel ns ne ker]
    exact le_antisymm (normRay.le_global good) (normRay.everywhere base good up unr)
  have approx := normRay.approximation fin sg eq h.1 (supported_single q x) hx
  have fn : (nonsplit d S).Finite := fin.subset fun _ hy => hy.1
  have : Finite ↥(nonsplit d S \ {q}) := fn.sdiff.to_subtype
  apply (binary_mem _ _).mpr
  refine binary_selmer fin base up unr (test_count fin h) testField testMap test_miss
    approx.tests_met ⟨a,mem⟩ ?_
  rintro (v|σ)
  · exact (binary_mem _ _).mp (loc v.val v.property.2)
  have real (b c : ℝ) (hc : 0 < c) : ∃ r s : ℝ, r^2 - b*s^2 = c :=
    ⟨Real.sqrt c,0,by simp [Real.sq_sqrt hc.le]⟩
  exact real (σ.val d) (σ.val a.val) (pos σ.val σ.property)

end
end ACSP.QuadraticForms
