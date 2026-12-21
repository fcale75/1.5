import ACSP.LocalNarrowMap
import ACSP.DualRestriction

/-! # Characters trivial at q come from S-units square at q -/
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
 {q : HeightOneSpectrum (𝓞 F)}
open LocalGroups TwoLines

def atLocalClass (q : Pl) (S : Set Pl) : SUnitClasses S →* Classes (Kᵥ q) :=
  QuotientGroup.lift _ ((squareClass _).comp ((localization q).comp (sUnits S).subtype)) (by
    rintro _ ⟨x,rfl⟩
    change squareClass _ (localization q (x^2).val) = 1
    rw [Subgroup.coe_pow,map_pow,map_pow,squareClass_sq])

theorem atLocalClass_one (x : sUnits S) :
    atLocalClass q S (unitClass S x) = 1 ↔ IsSquare ((ιᵥ q) x.val.val) :=
  class_one (localization q x.val)

theorem NormSign.split {x : sUnits S} {ψ : NarrowClasses S →* C2} (h : NormSign x ψ)
    (hq : q ∈ S) (sq : IsSquare ((ιᵥ q) x.val.val)) :
    (localNarrow hq).range ≤ ψ.ker := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ z
  exact h.2 (split_supported x.val.ne_zero sq (supported_single q y))

set_option maxHeartbeats 800000 in
theorem narrow_restriction (fin : S.Finite) (two : ContainsTwo S)
    (pr : PrincipalAway S) (tests : SquareTests localization S) (hq : q ∈ S)
    (off : TestsOff q S) (χ : NarrowClasses S →* C2) (triv : (localNarrow hq).range ≤ χ.ker) :
    ∃ x : sUnits S, IsSquare ((ιᵥ q) x.val.val) ∧ NormSign x χ := by
  obtain ⟨e,h⟩ := narrow_bijection fin two pr tests
  have := narrowSquares.finite fin
  have : Finite (SUnitClasses S) :=
    Nat.finite_of_card_ne_zero (by rw [unit_classes_order fin]; positivity)
  have := (local_square_bound q).1
  have size := (narrow_order fin two pr tests).trans (unit_classes_order fin).symm
  have split (a : SUnitClasses S) (ha : a ∈ (atLocalClass q S).ker) :
      (localNarrow hq).range ≤ (e a).ker := by
    obtain ⟨x,hx,hψ⟩ := h a
    apply hψ.split hq
    apply (atLocalClass_one x).mp
    rw [hx]
    exact ha
  obtain ⟨a,ha,rfl⟩ := dual_restriction (G := NarrowClasses S) (A := SUnitClasses S) (L := Classes (Kᵥ q)) size (atLocalClass q S) (localNarrow hq)
    (localNarrow_injective hq off) e e.injective split χ triv
  obtain ⟨x,hx,hψ⟩ := h a
  refine ⟨x,(atLocalClass_one x).mp ?_,hψ⟩
  rw [hx]
  exact ha

end
end ACSP.QuadraticForms
