import ACSP.RealNormSign

/-! # The product of real Hilbert symbols on principal elements -/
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
open LocalGroups TwoLines

def realHilbert (σ : F →+* ℝ) (d a : Fˣ) : C2 :=
  if 0 < σ d.val then 1 else embeddingSign σ a

omit [NumberField F] in
theorem realHilbert_value (σ : F →+* ℝ) (d a : Fˣ) :
    realHilbert σ d a = if σ d.val < 0 ∧ σ a.val < 0 then negativeSign else 1 := by
  rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr d.ne_zero) with h|h <;>
    rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr a.ne_zero) with k|k <;>
    simp [realHilbert,embeddingSign,h,k,not_lt.mpr h.le,not_lt.mpr k.le]

theorem real_norm_product {χ : 𝔸ᶠ[F]ˣ →* C2} {d : Fˣ} (ns : ¬ IsSquare d.val)
    (ker : globalNormSubgroup d.val ≤ χ.ker) (ne : χ ≠ 1) (a : Fˣ) :
    χ ((data F).δ a) = ∏ᶠ σ : F →+* ℝ, realHilbert σ d a := by
  let _ := Fintype.ofFinite (F →+* ℝ)
  choose b hb using (singleNegative_exists (F := F))
  let u := fun σ : F →+* ℝ => if 0 < σ a.val then (1 : Fˣ) else b σ
  have same (x y : C2) (e : x = 1 ↔ y = 1) : x = y :=
    (show ∀ r s : C2, (r = 1 ↔ s = 1) → r = s by decide) x y e
  have sign (σ : F →+* ℝ) : embeddingSign σ (∏ τ, u τ) = embeddingSign σ a := by
    rw [map_prod,Finset.prod_eq_single σ]
    · apply same
      rw [embeddingSign_one,embeddingSign_one]
      unfold u
      split
      · simp [*]
      simp [*,not_lt.mpr (hb σ).1.le]
    · intro τ _ diff
      rw [embeddingSign_one]
      unfold u
      split
      · simp
      exact (hb τ).2 σ (Ne.symm diff)
    simp
  have pos : a / (∏ τ, u τ) ∈ positiveAtComplex d.val := by
    intro σ _
    rw [← embeddingSign_one,map_div,sign,div_self']
  have h : χ ((data F).δ (a / (∏ τ, u τ))) = 1 :=
    ker ((le_sup_left : (positiveAtComplex d.val).map (data F).δ ≤ globalNormSubgroup d.val)
      ⟨_,pos,rfl⟩)
  rw [map_div,map_div,div_eq_one,map_prod,map_prod] at h
  rw [h,finprod_eq_prod_of_fintype]
  apply Finset.prod_congr rfl
  intro σ _
  apply same
  unfold realHilbert u
  by_cases ha : 0 < σ a.val
  · simp [ha,(embeddingSign_one σ a).mpr ha]
  rw [ite_eq_right ha,norm_character_real ns ker ne (hb σ)]
  split <;> simp [*,embeddingSign_one]

end
end ACSP.QuadraticForms
