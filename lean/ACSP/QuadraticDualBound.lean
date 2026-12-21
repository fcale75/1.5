import ACSP.DistinctNormCharacters

/-! # A finite group has at most its order many quadratic characters -/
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

theorem finite_dual (G : Type) [CommGroup G] [Finite G] : Finite (G →* C2) :=
  Finite.of_injective (fun f : G →* C2 => (f : G → C2)) DFunLike.coe_injective

theorem dual_bound (G : Type) [CommGroup G] [Finite G] : Nat.card (G →* C2) ≤ Nat.card G := by
  let _ := Fintype.ofFinite G
  have := finite_dual G
  let _ := Fintype.ofFinite (G →* C2)
  let f := fun χ : G →* C2 => TwoLines.weight.comp χ
  have inj : Function.Injective f := by
    intro χ ψ h
    ext x
    have e : TwoLines.weight (χ x) = TwoLines.weight (ψ x) := DFunLike.congr_fun h x
    exact (by decide : ∀ a b : C2, TwoLines.weight a = TwoLines.weight b → a = b) _ _ e
  have le := ((linearIndependent_monoidHom G ℤ).comp f inj).fintype_card_le_finrank
  rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Module.finrank_pi ℤ (ι := G)]

theorem dual_surjective {G I : Type} [CommGroup G] [Finite G] [Finite I]
    (f : I → (G →* C2)) (inj : Function.Injective f) (le : Nat.card G ≤ Nat.card I) :
    Function.Surjective f := by
  have := finite_dual G
  let _ := Fintype.ofFinite (G →* C2)
  let _ := Fintype.ofFinite I
  have eq := le_antisymm (Nat.card_le_card_of_injective f inj) ((dual_bound G).trans le)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2

end
end ACSP.QuadraticForms
