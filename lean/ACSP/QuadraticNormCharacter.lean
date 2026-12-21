import ACSP.NormRayPlaces

/-! # A nontrivial quadratic idele character trivial on everywhere local norms

This construction does not assume reciprocity or prescribe the value at
an inert prime. It works by counting S-unit classes in the two fields.
-/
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

def everywhereNorm (d : F) : Subgroup Ad where
  carrier := {x | ∀ v : Pl, component v x ∈ binaryGroup ((ιv v) d)}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy v => by
    rw [map_mul]
    exact (binaryGroup _).mul_mem (hx v) (hy v)
  inv_mem' := fun {x} hx v => by
    rw [map_inv]
    exact (binaryGroup _).inv_mem (hx v)

def globalNormSubgroup (d : F) : Subgroup Ad :=
  (positiveAtComplex d).map (data F).δ ⊔ everywhereNorm d

section
variable [Fact (∀ r : F, r^2 ≠ d+0*r)]
local instance : NumberField E := NumberField.of_module_finite F E

theorem normRay.everywhere (pr : PrincipalAway S) (good : GoodNormPlaces d S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S) :
    globalNormSubgroup d ≤ normRay d S := by
  apply sup_le le_sup_left
  intro x hx
  have fin := eventually_cofinite.mp (support x)
  let T := fin.toFinset
  let y := prescribe T (fun v => component v x)
  have hy : y ∈ normRay d S := by
    apply Subgroup.prod_mem
    intro v _
    apply normRay.supported (q := v) pr good up unr
    · exact fun w ne => congrArg Units.val (atOnePlace_away _ _ _ ne)
    rw [atOnePlace_same]
    exact hx v
  have mem : x / y ∈ normLevel d S := by
    constructor
    · intro v _
      rw [map_div]
      apply (binaryGroup _).div_mem (hx v)
      by_cases h : v ∈ T
      · rw [show component v y = component v x from prescribe_inside _ _ v h]
        exact hx v
      have e : component v y = 1 := by
        unfold y prescribe
        rw [map_prod]
        exact Finset.prod_eq_one fun w hw => atOnePlace_away _ _ _ (by rintro rfl; contradiction)
      rw [e]
      exact Subgroup.one_mem _
    intro v _
    rw [map_div,div_eq_one]
    by_cases h : v ∈ T
    · have e : component v y = component v x := prescribe_inside _ _ v h
      apply WithZero.coe_injective
      rw [coe_val,coe_val,← component_val,← component_val,e]
    have e : val v x = 1 := not_not.mp (mt fin.mem_toFinset.mpr h)
    exact e.trans (prescribe_outside _ _ v h).symm
  have res := (normRay d S).mul_mem ((le_sup_right : normLevel d S ≤ normRay d S) mem) hy
  rwa [div_mul_cancel] at res

end

theorem norm_character (ns : ¬ IsSquare d) :
    ∃ χ : Ad →* C2, IsLocallyConstant χ ∧ χ ≠ 1 ∧ globalNormSubgroup d ≤ χ.ker := by
  have nd : d ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  obtain ⟨q,hq⟩ := exists_nonsplit ns
  have : Fact (∀ r : F, r^2 ≠ d+0*r) :=
    ⟨fun r e => ns ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨R,fr,signs⟩ := signs_away (F := F)
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := E)
    ((fr.union (eventually_cofinite.mp (good_norm_places nd))).insert q)
  have h : q ∈ nonsplit d S := ⟨sub (Set.mem_insert _ _),hq⟩
  have sg := signs S (fun _ hr => sub (Or.inr (Or.inl hr)))
  have good : GoodNormPlaces d S := fun v hv => not_not.mp fun bad =>
    hv (sub (Or.inr (Or.inr bad)))
  obtain ⟨χ,lc,ne,ker⟩ := normRay.character fin base sg up unr h
  exact ⟨χ,lc,ne,(normRay.everywhere base good up unr).trans ker⟩

theorem globalNormSubgroup.proper (ns : ¬ IsSquare d) : globalNormSubgroup d ≠ ⊤ := by
  obtain ⟨χ,_,ne,ker⟩ := norm_character ns
  intro top
  exact ne (MonoidHom.ext fun x => MonoidHom.mem_ker.mp (ker (top.symm ▸ Subgroup.mem_top x)))

end
end ACSP.QuadraticForms
