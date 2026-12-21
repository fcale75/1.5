import ACSP.FrobeniusPlaces
import ACSP.GaloisFamily

/-!
# Quadratic characters and local reciprocity

The class field theory input identifies the values on inertia with
the values on local units. At each finite prime some uniformizer has
the prescribed Frobenius value. If the character kills local units,
all uniformizers give that same value.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Hecke
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

def Uniformizer (v : Pl) (x : Adˣ) : Prop :=
  Supported v x ∧ Valued.v (x.val v) = WithZero.exp (-1 : ℤ)

theorem Uniformizer.ratio {v : Pl} {x y : Adˣ} (hx : Uniformizer v x) (hy : Uniformizer v y) :
    Supported v (x*y⁻¹) ∧ x*y⁻¹ ∈ (integral F).units := by
  have sup (w : Pl) (h : w ≠ v) : component w (x*y⁻¹) = 1 := by
    have a : component w x = 1 := Units.ext (hx.1 w h)
    have b : component w y = 1 := Units.ext (hy.1 w h)
    rw [map_mul,map_inv,a,b,inv_one,mul_one]
  refine ⟨fun w h => congrArg Units.val (sup w h),(units_iff _).mpr ?_⟩
  intro w
  by_cases e : w = v
  · subst w
    rw [map_mul,map_inv,mul_inv_eq_one]
    apply WithZero.coe_injective
    rw [coe_val,coe_val,hx.2,hy.2]
  apply WithZero.coe_injective
  rw [coe_val,← component_val,sup w e,Units.val_one,map_one,WithZero.coe_one]

structure Reciprocity (F : Type) [Field F] [NumberField F] extends FrobeniusPlaces F where
  inertia : HeightOneSpectrum (𝓞 F) → Subgroup (Galois F)
  wild : HeightOneSpectrum (𝓞 F) → Subgroup (Galois F)
  closed : ∀ v, IsClosed (wild v : Set (Galois F))
  powers : ∀ (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
    ∀ H : OpenNormalSubgroup (wild v), ∃ n : ℕ, H.toOpenSubgroup.toSubgroup.index = p^n
  artin : ∀ χ : 𝔸ᶠ[F]ˣ →* C2, IsLocallyConstant χ → (∀ a : Fˣ, χ ((data F).δ a) = 1) →
    ∃ η : Galois F →* C2, IsLocallyConstant η ∧
      (∀ v, η '' (inertia v : Set (Galois F)) =
        χ '' {z | Supported v z ∧ z ∈ (integral F).units}) ∧
      ∀ v, ∃ x, Uniformizer v x ∧ η (frob v) = χ x

structure Associated (R : Reciprocity F) (χ : Adˣ →* C2) where
  η : Galois F →* C2
  lc : IsLocallyConstant η
  units : ∀ v, η '' (R.inertia v : Set (Galois F)) =
    χ '' {z | Supported v z ∧ z ∈ (integral F).units}
  frobenius : ∀ v, ∃ x, Uniformizer v x ∧ η (R.frob v) = χ x

def Reciprocity.character (R : Reciprocity F) (χ : Adˣ →* C2) (lc : IsLocallyConstant χ)
    (tr : ∀ a : Fˣ, χ ((data F).δ a) = 1) : Associated R χ := by
  let h := R.artin χ lc tr
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

namespace Associated
variable {R : Reciprocity F} {χ : 𝔸ᶠ[F]ˣ →* C2} (C : Associated R χ)

theorem ramified (v : Pl) {z : Adˣ} (sup : Supported v z) (unit : z ∈ (integral F).units)
    (ram : bit (χ z) = true) : ∃ g ∈ R.inertia v, bit (C.η g) = true := by
  obtain ⟨g,hg,e⟩ := (show χ z ∈ C.η '' (R.inertia v : Set (Galois F)) by
    rw [C.units]
    exact ⟨z,⟨sup,unit⟩,rfl⟩)
  exact ⟨g,hg,by rw [e,ram]⟩

theorem at_prime {v : Pl} {z : Adˣ} (uniform : Uniformizer v z)
    (triv : ∀ u, Supported v u → u ∈ (integral F).units → bit (χ u) = false) :
    bit (χ z) = bit (C.η (R.frob v)) := by
  obtain ⟨x,hx,eq⟩ := C.frobenius v
  obtain ⟨s,h⟩ := uniform.ratio hx
  have van := triv _ s h
  rw [eq]
  have e := bit_mul (χ (z*x⁻¹)) (χ x)
  rw [← map_mul,inv_mul_cancel_right,van,Bool.false_xor] at e
  exact e

end Associated
end
end ACSP.FiniteIdeles
