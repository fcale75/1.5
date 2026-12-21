import ACSP.NormPrimeDetection
import ACSP.BinaryStandard

/-! # The local norm conditions outside a finite set -/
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

attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem binary_good_unit (two : ‖(2 : K q)‖ = 1) (unit : ‖(ιv q) d‖ = 1)
    {x : Ad} (hx : val q x = 1) : component q x ∈ binaryGroup ((ιv q) d) := by
  have h : ‖(component q x).val‖ = 1 := by
    rw [Valued.toNormedField.norm_eq_one_iff,component_val,← coe_val,hx,WithZero.coe_one]
  have mem {y : K q} (hy : ‖y‖ = 1) : y ∈ q.adicCompletionIntegers F :=
    Valued.toNormedField.norm_le_one_iff.mp hy.le
  have inv {y : K q} (hy : ‖y‖ = 1) : y⁻¹ ∈ q.adicCompletionIntegers F :=
    mem (by rw [norm_inv,hy,inv_one])
  obtain ⟨u,_,w,_,e⟩ := Arithmetic.FiniteQuaternions.root_pair q
    (mem unit) (mem h) (inv unit) (inv h) (inv two)
    (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)) (component q x).ne_zero
  exact (binary_mem _ _).mpr ⟨u,w,e⟩

theorem normRay.le_global (good : GoodNormPlaces d S) :
    normRay d S ≤ globalNormSubgroup d := by
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  intro x hx v
  by_cases h : v ∈ S
  · exact hx.1 v h
  exact binary_good_unit (good v h).1 (good v h).2 (hx.2 v h)

theorem globalNormSubgroup.finite_level (ns : ¬ IsSquare d) :
    ∃ S : Set Pl, S.Finite ∧ PrincipalAway S ∧ GoodNormPlaces d S ∧
      globalNormSubgroup d = normRay d S := by
  have nd : d ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  have : Fact (∀ r : F, r^2 ≠ d+0*r) :=
    ⟨fun r e => ns ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := E)
    (eventually_cofinite.mp (good_norm_places nd))
  have good : GoodNormPlaces d S := fun _ hv => not_not.mp fun bad => hv (sub bad)
  exact ⟨S,fin,base,good,le_antisymm (normRay.everywhere base good up unr)
    (normRay.le_global good)⟩

theorem globalNormSubgroup.open_group (ns : ¬ IsSquare d) :
    IsOpen (globalNormSubgroup d : Set Ad) := by
  obtain ⟨S,fin,_,_,e⟩ := globalNormSubgroup.finite_level ns
  rw [e]
  exact normRay.open_group d fin

theorem globalNormSubgroup.finite (ns : ¬ IsSquare d) :
    Finite (Ad ⧸ globalNormSubgroup d) := by
  obtain ⟨S,fin,_,_,e⟩ := globalNormSubgroup.finite_level ns
  have le : squareRay S ≤ globalNormSubgroup d := by
    rw [e]
    refine sup_le_sup (Subgroup.map_mono ?_) ?_
    · exact fun a ha σ _ => ha σ
    intro x hx
    refine ⟨fun v hv => ?_,fun v _ => (units_iff _).mp hx.1 v⟩
    obtain ⟨r,eq⟩ := (isSquare_iff_exists_sq _).mp (hx.2 v hv)
    rw [eq]
    exact (binary_mem _ _).mpr ⟨r.val,0,by simp [Units.val_pow_eq_pow_val]⟩
  have h := (squareRay.quotient fin).1
  rw [Set.range_eq_univ.mpr (QuotientGroup.mk'_surjective _)] at h
  have := Set.finite_univ_iff.mp h
  exact Finite.of_surjective _ (QuotientGroup.map_surjective_of_surjective
    (squareRay S) (globalNormSubgroup d) (MonoidHom.id Ad) (QuotientGroup.mk'_surjective _) le)

end
end ACSP.QuadraticForms
