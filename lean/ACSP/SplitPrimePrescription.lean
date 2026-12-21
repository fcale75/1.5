import ACSP.PrescribedRealSigns

/-! # From prescribed square classes and one split prime to approximation modulo norms -/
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

local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {q : HeightOneSpectrum (𝓞 F)}

open FiniteIdeles

/-- The new prime v is allowed to depend on the local targets. -/
def SplitPrescription (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : F) (q : HeightOneSpectrum (𝓞 F)),
    ¬ IsSquare (algebraMap F (q.adicCompletion F) d) →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), q ∈ S →
    ∀ t : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletion F)ˣ,
    ∃ v ∉ S, IsSquare (algebraMap F (v.adicCompletion F) d) ∧
      ∃ a : Fˣ, Positive a.val ∧ (∀ w ∈ S, w ≠ q → IsSquare (localization w a * (t w)⁻¹)) ∧
        ∀ w ∉ S, w ≠ v → ord w a = 0

omit [Fact (∀ r : F, r^2 ≠ d+0*r)] [NumberField F] in
theorem positive_of_norm {x : Fˣ} (hx : x ∈ binaryGroup d) (σ : F →+* ℝ) (neg : σ d < 0) :
    0 < σ x.val := by
  obtain ⟨r,s,h⟩ := (binary_mem d x).mp hx
  apply lt_of_le_of_ne _ ((map_ne_zero σ).mpr x.ne_zero).symm
  rw [← h,map_sub,map_mul,map_pow,map_pow]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg _)).trans (sq_nonneg _))

theorem approximation_of_split (pr : SplitPrescription F)
    (fin : S.Finite) (signs : AllSigns S) (up : PrincipalAway (primesAbove (E) S))
    (unr : UnramifiedAway (E) S) (hq : q ∈ nonsplit d S) : NormApproximation d S q := by
  classical
  intro t sign
  obtain ⟨b,hb⟩ := signs sign
  let z := fun w => t w * (localization w b.val)⁻¹
  obtain ⟨v,hv,split,a,pos,localSq,off⟩ := pr d q hq.2 fin.toFinset
    (fin.mem_toFinset.mpr hq.1) z
  have outside : v ∉ S := mt fin.mem_toFinset.mpr hv
  obtain ⟨u,hu⟩ := remove_split unr up outside split a (fun w hw =>
    off w (mt fin.mem_toFinset.mp hw))
  refine ⟨u*b,fun w hw ne => ?_,fun σ => ?_⟩
  · obtain ⟨r,e⟩ := (isSquare_iff_exists_sq _).mp (localSq w (fin.mem_toFinset.mpr hw) ne)
    have first : localization w a * (z w)⁻¹ ∈ binaryGroup ((ιv w) d) := by
      rw [e]
      apply (binary_mem _ _).mpr
      exact ⟨r.val,0,by simp [Units.val_pow_eq_pow_val]⟩
    have second : localization w (a/u.val) ∈ binaryGroup ((ιv w) d) :=
      (binary_class_mem _ _).mp (binary_map (ιv w) d ((binary_class_mem _ _).mpr hu))
    have h := (binaryGroup _).div_mem first second
    change localization w (u.val*b.val) * (t w)⁻¹ ∈ _
    rw [map_div] at h
    rw [map_mul,show localization w u.val * localization w b.val * (t w)⁻¹ =
      localization w a * (z w)⁻¹ / (localization w a / localization w u.val) by
        unfold z
        rw [mul_inv_rev,inv_inv,mul_comm (localization w a),mul_div_assoc,div_div_cancel]
        ac_rfl]
    exact h
  intro neg
  have h := positive_of_norm hu σ neg
  rw [Units.val_div_eq_div_val,map_div₀] at h
  have p := (div_pos_iff_of_pos_left (pos σ)).mp h
  change 0 < σ (u.val*b.val).val * _
  rw [Units.val_mul,map_mul,mul_assoc]
  exact mul_pos p (hb σ)

end
end ACSP.QuadraticForms

