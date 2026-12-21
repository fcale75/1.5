import ACSP.NarrowSquareQuotient

/-! # Distinct S-unit square classes give distinct quadratic characters at level S -/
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

abbrev SUnitClasses (S : Set Pl) := sUnits S ⧸ (powMonoidHom 2 : sUnits S →* sUnits S).range

def unitClass (S : Set Pl) := QuotientGroup.mk' (powMonoidHom 2 : sUnits S →* sUnits S).range

theorem unitClass_one (x : sUnits S) : unitClass S x = 1 ↔ IsSquare x.val.val := by
  rw [← class_one]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp h
    rw [← hy]
    change squareClass F (y.val^2) = 1
    rw [map_pow,squareClass_sq]
  intro h
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff _).mp h
  change z^2 = x.val at hz
  exact (QuotientGroup.eq_one_iff _).mpr ⟨⟨z,sUnit_square (hz.symm ▸ x.property)⟩,Subtype.ext hz⟩

theorem unitClass_same (x y : sUnits S) (h : IsSquare (x.val.val * y.val.val)) :
    unitClass S x = unitClass S y := by
  apply QuotientGroup.eq.mpr
  apply (QuotientGroup.eq_one_iff _).mp
  apply (unitClass_one _).mpr
  rw [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  have hh := (IsSquare.sq x.val.val).inv.mul h
  rwa [sq,mul_inv_rev,← mul_assoc,mul_assoc _ _ x.val.val,inv_mul_cancel₀ x.val.ne_zero,mul_one] at hh

def NormSign (x : sUnits S) (χ : NarrowClasses S →* C2) : Prop :=
  (χ = 1 ↔ IsSquare x.val.val) ∧
    globalNormSubgroup x.val.val ≤ (χ.comp (QuotientGroup.mk' (narrowSquares S))).ker

theorem unit_character (two : ContainsTwo S) (x : sUnits S) :
    ∃ χ : NarrowClasses S →* C2, NormSign x χ := by
  by_cases h : IsSquare x.val.val
  · exact ⟨1,⟨fun _ => h,fun _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨χ,_,ne,k⟩ := norm_character h
  let f := QuotientGroup.lift (narrowSquares S) χ ((narrowSquares.le_norm two x).trans k)
  have nt : f ≠ 1 := by
    intro e
    apply ne
    ext z
    exact DFunLike.congr_fun e (QuotientGroup.mk' (narrowSquares S) z)
  exact ⟨f,iff_of_false nt h,k⟩

theorem NormSign.unique {x y : sUnits S} {χ : NarrowClasses S →* C2}
    (h : NormSign x χ) (k : NormSign y χ) : unitClass S x = unitClass S y := by
  by_cases e : χ = 1
  · exact ((unitClass_one _).mpr (h.1.mp e)).trans ((unitClass_one _).mpr (k.1.mp e)).symm
  apply unitClass_same
  have ne : χ.comp (QuotientGroup.mk' (narrowSquares S)) ≠ 1 := by
    intro z
    apply e
    apply MonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ u
    exact DFunLike.congr_fun z a
  exact PrimeSeries.norm_character_unique (mt h.1.mpr e) (mt k.1.mpr e) ne h.2 k.2

end
end ACSP.QuadraticForms
