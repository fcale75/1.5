import ACSP.LocalNormKernel

/-! # The class of one negative sign in a narrow quotient -/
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

def negativeSign : C2 := Multiplicative.ofAdd 1

theorem negativeSign_ne : negativeSign ≠ 1 := by decide

def embeddingSign (σ : F →+* ℝ) : Fˣ →* C2 where
  toFun x := if 0 < σ x.val then 1 else negativeSign
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul,map_mul]
    rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr x.ne_zero) with hx|hx <;>
      rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr y.ne_zero) with hy|hy
    · simp [not_lt.mpr hx.le,not_lt.mpr hy.le,mul_pos_of_neg_of_neg hx hy,
        show negativeSign * negativeSign = 1 by decide]
    · simp [not_lt.mpr hx.le,hy,not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le]
    · simp [hx,not_lt.mpr hy.le,not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le]
    · simp [hx,hy,mul_pos hx hy]

omit [NumberField F] in
theorem embeddingSign_one (σ : F →+* ℝ) (x : Fˣ) :
    embeddingSign σ x = 1 ↔ 0 < σ x.val := by
  change (if 0 < σ x.val then (1 : C2) else negativeSign) = 1 ↔ _
  split <;> simp [*,negativeSign_ne]

def unitSign (σ : F →+* ℝ) (S : Set Pl) : SUnitClasses S →* C2 :=
  QuotientGroup.lift _ ((embeddingSign σ).comp (sUnits S).subtype) (by
    rintro _ ⟨u,rfl⟩
    change embeddingSign σ (u^2).val = 1
    rw [Subgroup.coe_pow,map_pow]
    exact (show ∀ z : C2, z^2 = 1 by decide) _)

def singleNegative (σ : F →+* ℝ) (b : Fˣ) : Prop :=
  σ b.val < 0 ∧ ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ b.val

theorem singleNegative_exists (σ : F →+* ℝ) : ∃ b : Fˣ, singleNegative σ b := by
  obtain ⟨R,_,h⟩ := signs_away (F := F)
  obtain ⟨b,hb⟩ := h R le_rfl (fun τ => if τ = σ then -1 else 1)
  refine ⟨b.val,by simpa using hb σ,fun τ ne => ?_⟩
  simpa [ne] using hb τ

def realNarrow (S : Set Pl) (b : Fˣ) : C2 →* NarrowClasses S where
  toFun t := if t = 1 then 1 else QuotientGroup.mk' (narrowSquares S) ((data F).δ b)
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    by_cases hx : x = 1
    · rw [hx,one_mul,ite_eq_left rfl]
      exact (one_mul (M := NarrowClasses S) _).symm
    by_cases hy : y = 1
    · rw [hy,mul_one,ite_eq_left rfl]
      exact (mul_one (M := NarrowClasses S) _).symm
    have eq := (show ∀ a b : C2, a ≠ 1 → b ≠ 1 → a*b = 1 by decide) x y hx hy
    rw [ite_eq_right hx,ite_eq_right hy,ite_eq_left eq,← map_mul,← map_mul]
    symm
    apply (QuotientGroup.eq_one_iff _).mpr
    apply (le_sup_left : (positiveElements F).map (data F).δ ≤ narrowSquares S)
    refine ⟨_,fun σ => ?_,rfl⟩
    rw [Units.val_mul,map_mul]
    exact mul_self_pos.mpr ((map_ne_zero σ).mpr b.ne_zero)

theorem realNarrow_injective {σ : F →+* ℝ} {b : Fˣ} (sign : singleNegative σ b)
    (tests : SquareTests localization S) : Function.Injective (realNarrow S b) := by
  apply (injective_iff_map_eq_one _).mpr
  intro t h
  by_contra ne
  change (if t = 1 then 1 else QuotientGroup.mk' (narrowSquares S) ((data F).δ b)) = 1 at h
  rw [ite_eq_right ne] at h
  have mem : (data F).δ b ∈ narrowSquares S := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨_,⟨a,pos,rfl⟩,y,hy,e⟩ := Subgroup.mem_sup.mp mem
  have eq : (data F).δ (b/a) = y := by rw [map_div,← e,mul_div_cancel_left]
  have m : b/a ∈ sUnits S := fun v hv =>
    (agrees v _).symm.trans ((congrArg (val v) eq).trans (hy.2 v hv))
  have sq : IsSquare (b/a).val := by
    apply (unitClass_one (S := S) ⟨_,m⟩).mp
    apply unit_test tests
    intro v hv
    change IsSquare (component v ((data F).δ (b/a))).val
    rw [eq]
    have u := hy.1 v hv
    rwa [map_zero,zero_binary] at u
  obtain ⟨w,hw⟩ := sq.map σ
  rw [Units.val_div_eq_div_val,map_div₀] at hw
  exact (not_lt.mpr (mul_self_nonneg w)) (hw ▸ div_neg_of_neg_of_pos sign.1 (pos σ) : w*w < 0)

end
end ACSP.QuadraticForms
