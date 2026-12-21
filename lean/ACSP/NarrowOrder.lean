import ACSP.LocalSignsOrder

/-! # Exhausting the quadratic characters at sufficiently large level -/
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

open TwoLines

theorem narrow_order (fin : S.Finite) (two : ContainsTwo S)
    (pr : PrincipalAway S) (tests : SquareTests localization S) :
    Nat.card (NarrowClasses S) = 2 ^ (Nat.card (InfinitePlace F) + S.ncard) := by
  obtain ⟨f⟩ := narrow_injection pr tests
  obtain ⟨h,upper⟩ := local_signs_bound fin two
  have le := (Nat.card_le_card_of_injective f f.injective).trans upper
  rw [Nat.card_prod,unit_classes_order fin,sq] at le
  exact le_antisymm (Nat.le_of_mul_le_mul_right le (by positivity)) (narrow_lower fin two)

theorem narrow_character (fin : S.Finite) (two : ContainsTwo S)
    (pr : PrincipalAway S) (tests : SquareTests localization S)
    (χ : NarrowClasses S →* C2) :
    ∃! u : SUnitClasses S, ∃ x : sUnits S, unitClass S x = u ∧ NormSign x χ := by
  obtain ⟨x,h⟩ := norm_sign_of_bound fin two (narrow_order fin two pr tests).le χ
  refine ⟨unitClass S x,⟨x,rfl,h⟩,?_⟩
  rintro _ ⟨y,rfl,hy⟩
  exact hy.unique h

theorem narrow_bijection (fin : S.Finite) (two : ContainsTwo S)
    (pr : PrincipalAway S) (tests : SquareTests localization S) :
    ∃ e : SUnitClasses S ≃ (NarrowClasses S →* C2),
      ∀ u, ∃ x : sUnits S, unitClass S x = u ∧ NormSign x (e u) := by
  obtain ⟨f,inj,h⟩ := unit_injection two
  have := narrowSquares.finite fin
  have : Finite (SUnitClasses S) :=
    Nat.finite_of_card_ne_zero (by rw [unit_classes_order fin]; positivity)
  have onto := dual_surjective (I := SUnitClasses S) (G := NarrowClasses S) f inj
    ((narrow_order fin two pr tests).trans (unit_classes_order fin).symm).le
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,h⟩

end
end ACSP.QuadraticForms
