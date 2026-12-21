import ACSP.NormUnitParity

/-! # Local norms at every finite place lie in the norm subgroup -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

open LocalGroups
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

def GoodNormPlaces (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ v ∉ S, ‖(2 : K v)‖ = 1 ∧ ‖(ιv v) d‖ = 1

theorem good_norm_places (nd : d ≠ 0) :
    ∀ᶠ v : Pl in cofinite, ‖(2 : K v)‖ = 1 ∧ ‖(ιv v) d‖ = 1 := by
  filter_upwards [unit_outside (two_ne_zero : (2:F) ≠ 0),unit_outside nd] with v h k
  exact ⟨by rwa [map_ofNat] at h,k⟩

theorem normRay.inert (pr : PrincipalAway S) (good : GoodNormPlaces d S)
    (out : q ∉ S) (ns : ¬ IsSquare ((ιv q) d))
    {x : Ad} (supp : Supported q x) (norm : component q x ∈ binaryGroup ((ιv q) d)) :
    x ∈ normRay d S := by
  obtain ⟨u,hu⟩ := binary_even_outside (good q out).1 (good q out).2 ns norm
  let y := atOnePlace q u
  have sy : Supported q y := fun v ne => congrArg Units.val (atOnePlace_away q u v ne)
  have mem : x / y^2 ∈ normLevel d S := by
    constructor
    · intro v hv
      have ne : v ≠ q := by rintro rfl; contradiction
      have hx : component v x = 1 := Units.ext (supp v ne)
      have hy : component v y = 1 := Units.ext (sy v ne)
      rw [map_div,map_pow,hx,hy,one_pow,div_one]
      exact Subgroup.one_mem _
    intro v _
    rw [map_div,map_pow]
    by_cases ne : v = q
    · subst v
      exact div_eq_one.mpr hu
    rw [supp.outside v ne,sy.outside v ne,one_pow,div_one]
  have h := (normRay d S).mul_mem ((le_sup_right : normLevel d S ≤ normRay d S) mem)
    (normRay.squares d pr y)
  rwa [div_mul_cancel] at h

variable [Fact (∀ r : F, r^2 ≠ d+0*r)]
local instance : NumberField E := NumberField.of_module_finite F E

theorem normRay.split (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) (out : q ∉ S) (sq : IsSquare ((ιv q) d))
    {x : Ad} (supp : Supported q x) : x ∈ normRay d S := by
  obtain ⟨a,ha,eq,away⟩ := norm_at_split unr up out sq (val q x).toAdd
  have pos : a ∈ positiveAtComplex d := positive_of_norm ha
  refine Subgroup.mem_sup.mpr ⟨_,⟨a,pos,rfl⟩,x / (data F).δ a,?_,mul_div_cancel _ _⟩
  constructor
  · intro v hv
    have hx : component v x = 1 := Units.ext (supp v (by rintro rfl; contradiction))
    rw [map_div,hx,one_div]
    apply (binaryGroup _).inv_mem
    exact (binary_class_mem _ _).mp (binary_map (ιv v) d ((binary_class_mem _ _).mpr ha))
  intro v hv
  rw [map_div,div_eq_one]
  apply Eq.symm
  apply (agrees v a).trans
  by_cases ne : v = q
  · subst v
    exact congrArg Multiplicative.ofAdd eq
  rw [supp.outside v ne]
  exact (ord_eq v a).mp (away v hv ne)

theorem normRay.supported (pr : PrincipalAway S) (good : GoodNormPlaces d S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S)
    {x : Ad} (supp : Supported q x) (norm : component q x ∈ binaryGroup ((ιv q) d)) :
    x ∈ normRay d S := by
  by_cases h : q ∈ S
  · apply (le_sup_right : normLevel d S ≤ normRay d S)
    refine ⟨fun v _ => ?_,fun v hv => supp.outside v (by rintro rfl; contradiction)⟩
    by_cases eq : v = q
    · subst v
      exact norm
    rw [show component v x = 1 from Units.ext (supp v eq)]
    exact Subgroup.one_mem _
  by_cases sq : IsSquare ((ιv q) d)
  · exact normRay.split up unr h sq supp
  exact normRay.inert pr good h sq supp norm

end
end ACSP.QuadraticForms
