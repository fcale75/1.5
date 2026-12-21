import ACSP.ArtinImage

/-! # Prescribing the components of a finite idele -/
namespace ACSP.FiniteIdeles
open Filter Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ

open LocalGroups

theorem atOnePlace_same (p : Pl) (x : (p.adicCompletion F)ˣ) :
    component p (atOnePlace p x) = x := by
  rw [← coordinates_apply]
  unfold atOnePlace
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  exact RestrictedProduct.mulSingle_eq_same _ _ _

theorem atOnePlace_away (p : Pl) (x : (p.adicCompletion F)ˣ) (v : Pl) (ne : v ≠ p) :
    component v (atOnePlace p x) = 1 := by
  rw [← coordinates_apply]
  unfold atOnePlace
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  exact RestrictedProduct.mulSingle_eq_of_ne (fun v => localUnits v) x ne

variable (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)

def prescribe : Ad := ∏ p ∈ S, atOnePlace p (x p)

theorem prescribe_inside (v : Pl) (h : v ∈ S) : component v (prescribe S x) = x v := by
  rw [prescribe,map_prod,Finset.prod_eq_single v]
  · exact atOnePlace_same _ _
  · exact fun p _ ne => atOnePlace_away p _ _ ne.symm
  · exact fun hv => (hv h).elim

theorem prescribe_outside (v : Pl) (h : v ∉ S) : val v (prescribe S x) = 1 := by
  have e : component v (prescribe S x) = 1 := by
    rw [prescribe,map_prod]
    exact Finset.prod_eq_one fun p hp => atOnePlace_away p _ v (by rintro rfl; contradiction)
  apply WithZero.coe_injective
  rw [coe_val,← component_val,e,Units.val_one,map_one,WithZero.coe_one]

theorem prescribe_image {A : Type} [CommGroup A] {P : FrobeniusPlaces F}
    {χ : Ad →* A} {η : Galois F →* A}
    (units : ∀ p : Pl, η '' (P.inertiaGroup p : Set (Galois F)) =
      χ '' {z | Supported p z ∧ z ∈ (integral F).units})
    (uniform : ∀ p : Pl, ∃ u, Uniformizer p u ∧ η (P.frob p) = χ u) :
    χ (prescribe S x) ∈ η.range := by
  rw [prescribe,map_prod]
  refine η.range.prod_mem fun p _ => supported_image (units p) (uniform p) ?_
  intro v ne
  rw [← component_val,atOnePlace_away p _ _ ne,Units.val_one]

end
end ACSP.FiniteIdeles

