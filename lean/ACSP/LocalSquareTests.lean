import ACSP.NarrowLowerBound

/-! # Detecting S-unit classes by their images in the completions -/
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


theorem units_square_iff {L : Type} [Field L] (x : Lˣ) :
    IsSquare x ↔ IsSquare x.val := by
  constructor
  · exact fun h => h.map (Units.coeHom _)
  rintro ⟨y,h⟩
  have ne : y ≠ 0 := left_ne_zero_of_mul (h.symm.trans_ne x.ne_zero)
  exact ⟨Units.mk0 y ne,Units.ext h⟩

theorem even_at_square {x : Fˣ} {v : Pl} (h : IsSquare (localization v x)) :
    Even (v.valuationOfNeZero x).toAdd := by
  obtain ⟨y,e⟩ := h
  let z := atOnePlace v y
  have valEq : val v ((data F).δ x) = val v (z*z) := by
    have c : component v ((data F).δ x) = component v (z*z) := by
      rw [map_mul,show component v z = y from atOnePlace_same v y]
      exact e
    apply WithZero.coe_injective
    rw [coe_val,coe_val,← component_val,← component_val,c]
  rw [((agrees v x).symm.trans valEq),map_mul,toAdd_mul]
  exact ⟨_,rfl⟩

theorem unit_test (tests : SquareTests localization S) (u : sUnits S)
    (sq : ∀ v ∈ S, IsSquare (localization v u.val).val) :
    unitClass S u = 1 := by
  have loc : ∀ v ∈ S, IsSquare (localization v u.val) :=
    fun v hv => (units_square_iff _).mpr (sq v hv)
  apply (unitClass_one _).mpr
  apply (units_square_iff _).mp
  refine tests _ ?_ loc
  intro v _
  by_cases hv : v ∈ S
  · exact even_at_square (loc v hv)
  rw [u.property v hv,toAdd_one]
  exact Even.zero

abbrev LocalSigns (S : Set Pl) := ((F →+* ℝ) → Bool) × (∀ v : S, Classes (Kᵥ v.val))

def signsAt (S : Set Pl) (a : Fˣ) (y : Ad) : LocalSigns S :=
  (fun σ => decide (0 < σ a.val),fun i => squareClass _ (component i.val y))

theorem signsAt_equal {a b : Fˣ} {x y : Ad} (e : signsAt S a x = signsAt S b y) :
    a/b ∈ positiveElements F ∧ ∀ v ∈ S, IsSquare (component v (x/y)).val := by
  constructor
  · intro σ
    have h : 0 < σ a.val ↔ 0 < σ b.val := by
      simpa [signsAt] using congrFun (congrArg Prod.fst e) σ
    rw [Units.val_div_eq_div_val,map_div₀]
    by_cases p : 0 < σ a.val
    · exact div_pos p (h.mp p)
    exact div_pos_of_neg_of_neg
      ((not_lt.mp p).lt_of_ne ((map_ne_zero _).mpr a.ne_zero))
      ((not_lt.mp (mt h.mpr p)).lt_of_ne ((map_ne_zero _).mpr b.ne_zero))
  intro v hv
  apply (class_one _).mp
  rw [map_div,map_div,div_eq_one]
  exact congrFun (congrArg Prod.snd e) ⟨v,hv⟩

end
end ACSP.QuadraticForms
