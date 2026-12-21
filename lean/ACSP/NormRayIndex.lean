import ACSP.NormRay
import ACSP.RayPrescription

/-! # The first inequality for quadratic extensions -/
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

theorem normRay.all_patterns (fin : S.Finite) (signs : AllSigns S)
    (top : normRay d S = ⊤) : AllNormPatterns d S := by
  intro t sign
  obtain ⟨b,hb⟩ := signs sign
  let z := fun v => t v / localization v b.val
  let y := prescribe fin.toFinset z
  have mem : y ∈ normRay d S := top.symm ▸ Subgroup.mem_top _
  obtain ⟨_,⟨a,ha,rfl⟩,u,hu,e⟩ := Subgroup.mem_sup.mp mem
  have unit : a ∈ sUnits S := by
    intro v hv
    have h : val v y = 1 := prescribe_outside _ _ _ (mt fin.mem_toFinset.mp hv)
    rw [← e,map_mul,hu.2 v hv,mul_one] at h
    exact (agrees v a).symm.trans h
  refine ⟨⟨a,unit⟩*b,fun v hv => ?_,fun σ neg => ?_⟩
  · have hv' : component v y = z v := prescribe_inside _ _ _ (fin.mem_toFinset.mpr hv)
    rw [← e,map_mul] at hv'
    change localization v a * component v u = t v / localization v b.val at hv'
    have eq := eq_div_iff_mul_eq'.mp hv'
    change localization v (a*b.val) * (t v)⁻¹ ∈ _
    rw [map_mul,← eq,mul_right_comm (localization v a) (component v u),mul_inv_rev,
      mul_comm (component v u)⁻¹,← mul_assoc,mul_inv_cancel,one_mul]
    exact (binaryGroup _).inv_mem (hu.1 v hv)
  change 0 < σ (a*b.val).val * _
  rw [Units.val_mul,map_mul,mul_assoc]
  exact mul_pos (ha σ neg) (hb σ)

variable [Fact (∀ r : F, r^2 ≠ d+0*r)]
local instance : NumberField E := NumberField.of_module_finite F E

theorem normRay.proper (fin : S.Finite) (pr : PrincipalAway S) (signs : AllSigns S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S)
    (hq : q ∈ nonsplit d S) : normRay d S ≠ ⊤ :=
  fun top => missing_pattern fin pr up unr hq (normRay.all_patterns fin signs top)

/-- The finite idele character has order two. It kills all the prescribed
local norms and is trivial on principal elements positive at the nonsplit
real places. -/
theorem normRay.character (fin : S.Finite) (pr : PrincipalAway S) (signs : AllSigns S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S)
    (hq : q ∈ nonsplit d S) :
    ∃ χ : Ad →* C2, IsLocallyConstant χ ∧ χ ≠ 1 ∧ normRay d S ≤ χ.ker := by
  obtain ⟨x,hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr
    (normRay.proper fin pr signs up unr hq))
  obtain ⟨χ,lc,ker,eq⟩ := quadratic_separation _ (normRay.open_group d fin)
    (normRay.squares d pr) hx.2
  refine ⟨χ,lc,?_,ker⟩
  rintro rfl
  exact (by decide : (1 : C2) ≠ Multiplicative.ofAdd 1) eq

end
end ACSP.QuadraticForms
