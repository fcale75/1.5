import ACSP.QuadraticNormIndex

/-! # All norm patterns can be matched away from a place detecting the character -/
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


theorem normRay.approximation (fin : S.Finite) (signs : AllSigns S)
    {χ : Ad →* C2} (ker : normRay d S = χ.ker) (hq : q ∈ S)
    {π : Ad} (support : Supported q π) (ne : χ π ≠ 1) :
    NormApproximation d S q := by
  intro t sign
  obtain ⟨b,hb⟩ := signs sign
  let target := fun v => t v / localization v b.val
  let y := prescribe fin.toFinset target
  obtain ⟨z,supp,eq⟩ : ∃ z : Ad, Supported q z ∧ χ (y*z) = 1 := by
    by_cases h : χ y = 1
    · exact ⟨1,fun _ _ => rfl,by rwa [mul_one]⟩
    have same : ∀ a b : C2, a ≠ 1 → b ≠ 1 → a = b := by decide
    exact ⟨π⁻¹,fun v ne => Units.ext_iff.mp (show component v π⁻¹ = 1 by
      rw [map_inv,show component v π = 1 from Units.ext (support v ne),inv_one]),
      by rw [map_mul,map_inv,same _ _ h ne,mul_inv_cancel]⟩
  have mem : y*z ∈ normRay d S := ker.symm ▸ MonoidHom.mem_ker.mpr eq
  obtain ⟨_,⟨a,ha,rfl⟩,u,hu,e⟩ := Subgroup.mem_sup.mp mem
  have unit : a ∈ sUnits S := by
    intro v hv
    have h : val v (y*z) = 1 := by
      rw [map_mul,show val v y = 1 from prescribe_outside _ _ _ (mt fin.mem_toFinset.mp hv),
        supp.outside v (by rintro rfl; contradiction),one_mul]
    rw [← e,map_mul,hu.2 v hv,mul_one] at h
    exact (agrees v a).symm.trans h
  refine ⟨⟨a,unit⟩*b,fun v hv diff => ?_,fun σ neg => ?_⟩
  · have hv' : component v (y*z) = target v := by
      rw [map_mul,show component v z = 1 from Units.ext (supp v diff),mul_one]
      exact prescribe_inside _ _ _ (fin.mem_toFinset.mpr hv)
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

end
end ACSP.QuadraticForms
