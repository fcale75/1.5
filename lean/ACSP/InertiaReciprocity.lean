import ACSP.InertiaPlaces

/-! # Both applications of class field theory from one finite order statement -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum IsUltrametricDist
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2
open Arithmetic.FiniteIsometries.AtOdd
open scoped NumberField.AdeleRing
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra
variable (P : FrobeniusPlaces F) {v : HeightOneSpectrum (𝓞 F)}
local notation "Kᵥ" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


/-- Arithmetic Frobenius convention. Even at a ramified place some
uniformizer has the value of the chosen lift, since units map onto
the inertia image. -/
def ClassFieldTheory (P : FrobeniusPlaces F) : Prop :=
  ∀ {A : Type} [CommGroup A] (χ : 𝔸ᶠ[F]ˣ →* A), (Set.range χ).Finite →
    IsLocallyConstant χ →
    (∀ a : Fˣ, (∀ σ : F →+* ℝ, 0 < σ a.val) → χ ((data F).δ a) = 1) →
    ∃ η : Galois F →* A, IsLocallyConstant η ∧
      (∀ w : Pl, η '' (P.inertiaGroup w : Set (Galois F)) =
        χ '' {z | Supported w z ∧ z ∈ (integral F).units}) ∧
      ∀ w : Pl, ∃ x, Uniformizer w x ∧ η (P.frob w) = χ x

namespace FrobeniusPlaces

def reciprocity (cft : ClassFieldTheory P) : Reciprocity F where
  toFrobeniusPlaces := P
  inertia := P.inertiaGroup
  wild := P.wildGroup
  closed := P.wild_closed
  powers := P.wild_powers
  artin χ lc tr := cft χ (Set.toFinite _) lc (fun x _ => tr x)

theorem artin_units (cft : ClassFieldTheory P) : ArtinAtUnits (P.reciprocity cft) := by
  intro χ fin lc tr
  obtain ⟨η,hη,units,frob⟩ := cft χ fin lc tr
  refine ⟨η,hη,fun w hw => ⟨?_,?_⟩⟩
  · intro g hg
    obtain ⟨z,hz,e⟩ := (show η g ∈ χ '' {z | Supported w z ∧ z ∈ (integral F).units} by
      rw [← units]
      exact ⟨g,hg,rfl⟩)
    exact e.symm.trans (hw z hz.1 hz.2)
  · intro z hz
    obtain ⟨x,hx,eq⟩ := frob w
    have ratio := hx.ratio hz
    have h := hw _ ratio.1 ratio.2
    rw [map_mul,map_inv,mul_inv_eq_one] at h
    exact eq.trans h

def characters (ar : P.arithmetic) (cft : ClassFieldTheory P) :
    AbelianInput (P.reciprocity cft) :=
  abelian _ (fun _ => rfl) ar (P.artin_units cft)

theorem local_data (ar : P.arithmetic) (cft : ClassFieldTheory P) :
    InertiaInput (P.reciprocity cft) :=
  inertia_input _ (fun _ => rfl) ar

end FrobeniusPlaces

end
end ACSP.FiniteIdeles
