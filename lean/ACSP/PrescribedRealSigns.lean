import ACSP.BinaryApproximation
import ACSP.TernaryFromBinary
import ACSP.QualitativeChebotarev

/-! # Real sign patterns on S-units for S large enough -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses Filter
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

private theorem signs (s : (F →+* ℝ) → Bool) :
    ∃ a : Fˣ, ∀ σ : F →+* ℝ, if s σ then 0 < σ a.val else σ a.val < 0 := by
  classical
  by_cases empty : IsEmpty (F →+* ℝ)
  · exact ⟨1,fun σ => isEmptyElim σ⟩
  obtain ⟨τ⟩ := not_isEmpty_iff.mp empty
  let p := fun σ : F →+* ℝ => InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have inj : Function.Injective p := by
    intro σ ρ h
    have eq := InfinitePlace.mk_eq_iff.mp h
    have real : ComplexEmbedding.conjugate (Complex.ofRealHom.comp σ) =
        Complex.ofRealHom.comp σ := RingHom.ext fun x => Complex.conj_ofReal (σ x)
    rw [real,or_self] at eq
    exact RingHom.ext fun x => Complex.ofReal_injective (DFunLike.congr_fun eq x)
  have dense := AbsoluteValue.denseRange_algebraMap_pi
    (v := fun σ => (p σ).val) (fun σ => (p σ).isNontrivial)
    (fun _ _ ne h => ne (inj (InfinitePlace.eq_iff_isEquiv.mpr h)))
  let b := fun σ => if s σ then (1 : F) else -1
  let z := fun σ => WithAbs.toAbs (p σ).val (b σ)
  obtain ⟨x,hx⟩ := dense.exists_dist_lt z zero_lt_one
  have good (σ : F →+* ℝ) : if s σ then 0 < σ x else σ x < 0 := by
    have h := (dist_pi_lt_iff zero_lt_one).mp hx σ
    rw [dist_eq_norm,WithAbs.norm_eq_apply_ofAbs] at h
    change ‖((σ (b σ - x)) : ℂ)‖ < 1 at h
    rw [Complex.norm_real,Real.norm_eq_abs,map_sub] at h
    unfold b at h
    split <;> rename_i e
    · simp only [e,ite_true,map_one] at h
      linarith [(abs_lt.mp h).2]
    simp [e] at h
    linarith [(abs_lt.mp h).1]
  have nz : x ≠ 0 := by
    intro e
    have h := good τ
    rw [e,map_zero] at h
    split at h <;> exact lt_irrefl _ h
  exact ⟨Units.mk0 x nz,good⟩

def AllSigns (S : Set (HeightOneSpectrum (𝓞 F))) :=
  ∀ s : (F →+* ℝ) → ℝˣ, ∃ a : sUnits S, ∀ σ : F →+* ℝ, 0 < σ a.val.val * (s σ).val⁻¹

theorem signs_away :
    ∃ R : Set Pl, R.Finite ∧ ∀ S : Set Pl, R ⊆ S → AllSigns S := by
  classical
  choose a ha using (signs (F := F))
  have all : ∀ᶠ v : Pl in cofinite, ∀ s, ord v (a s) = 0 :=
    eventually_all.mpr fun s => ord_support _
  refine ⟨_,eventually_cofinite.mp all,?_⟩
  intro S sub t
  let s := fun σ => decide (0 < (t σ).val)
  have mem : a s ∈ sUnits S := (sUnits_iff _ _).mpr fun v hv =>
    not_not.mp (mt (@sub v) hv) s
  refine ⟨⟨_,mem⟩,fun σ => ?_⟩
  have h := ha s σ
  change 0 < σ (a s).val * (t σ).val⁻¹
  by_cases pos : 0 < (t σ).val
  · exact mul_pos (by simpa [s,pos] using h) (inv_pos.mpr pos)
  have neg := lt_of_le_of_ne (not_lt.mp pos) (t σ).ne_zero
  exact mul_pos_of_neg_of_neg (by simpa [s,pos] using h) (inv_lt_zero.mpr neg)

end
end ACSP.QuadraticForms

