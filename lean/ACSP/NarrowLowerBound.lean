import ACSP.SUnitCharacters

/-! # The lower bound on the size of the narrow quotient -/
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

theorem unit_classes_order (fin : S.Finite) :
    Nat.card (SUnitClasses S) = 2 ^ (Nat.card (InfinitePlace F) + S.ncard) :=
  sUnit_order fin

theorem unit_injection (two : ContainsTwo S) :
    ∃ f : SUnitClasses S → (NarrowClasses S →* C2), Function.Injective f ∧
      ∀ u, ∃ x : sUnits S, unitClass S x = u ∧ NormSign x (f u) := by
  choose r hr using (show ∀ u : SUnitClasses S, ∃ x : sUnits S, unitClass S x = u from
    QuotientGroup.mk'_surjective _)
  choose f hf using fun u => unit_character two (r u)
  refine ⟨f,?_,fun u => ⟨r u,hr u,hf u⟩⟩
  intro u v e
  exact (hr u).symm.trans ((NormSign.unique (e ▸ hf u : NormSign (r u) (f v)) (hf v)).trans (hr v))

set_option maxHeartbeats 700000 in
theorem narrow_lower (fin : S.Finite) (two : ContainsTwo S) :
    2 ^ (Nat.card (InfinitePlace F) + S.ncard) ≤ Nat.card (NarrowClasses S) := by
  obtain ⟨f,inj,_⟩ := unit_injection two
  have := narrowSquares.finite fin
  have := finite_dual (NarrowClasses S)
  rw [← unit_classes_order fin]
  exact (Nat.card_le_card_of_injective f inj).trans (dual_bound (NarrowClasses S))

theorem norm_sign_of_bound (fin : S.Finite) (two : ContainsTwo S)
    (upper : Nat.card (NarrowClasses S) ≤ 2 ^ (Nat.card (InfinitePlace F) + S.ncard))
    (χ : NarrowClasses S →* C2) : ∃ x : sUnits S, NormSign x χ := by
  obtain ⟨f,inj,h⟩ := unit_injection two
  have := narrowSquares.finite fin
  have : Finite (SUnitClasses S) :=
    Nat.finite_of_card_ne_zero (by rw [unit_classes_order fin]; positivity)
  obtain ⟨u,rfl⟩ := dual_surjective f inj (upper.trans_eq (unit_classes_order fin).symm) χ
  obtain ⟨x,_,hx⟩ := h u
  exact ⟨x,hx⟩

end
end ACSP.QuadraticForms
