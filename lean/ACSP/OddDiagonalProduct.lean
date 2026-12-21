import ACSP.WildAtTwo
import ACSP.SplitByTraces

/-! # A product over the diagonal subgroup of the local image -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix Classical
noncomputable section
variable {W G Y k R Ω : Type} [Group W] [Group G] [Group Y] [Field k]
    [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : W →* Y} {ε : Quadratic W} {w : W}


def rotations (ρ : W →* Y) (ε : Quadratic W) : Subgroup Y :=
  (ρ.comp ε.ker.subtype).range

namespace rotations
variable (ρ ε)

theorem preimage (x : rotations ρ ε) : ∃ a : W, ε a = 1 ∧ ρ a = x.val := by
  obtain ⟨a,h⟩ := x.property
  exact ⟨a,a.property,h⟩

def lift (x : rotations ρ ε) := (preimage ρ ε x).choose

theorem lift_sign (x : rotations ρ ε) : ε (lift ρ ε x) = 1 :=
  (preimage ρ ε x).choose_spec.1

theorem lift_image (x : rotations ρ ε) : ρ (lift ρ ε x) = x.val :=
  (preimage ρ ε x).choose_spec.2

variable {ρ ε} (g r : W) (h : ε g = ε r)

def translate (h : ε g = ε r) (x : rotations ρ ε) : rotations ρ ε := by
  refine ⟨ρ g * x.val * (ρ r)⁻¹,?_⟩
  refine ⟨⟨g * lift ρ ε x * r⁻¹,?_⟩,?_⟩
  · change ε (g * lift ρ ε x * r⁻¹) = 1
    rw [map_mul,map_mul,map_inv,lift_sign,mul_one,h,mul_inv_cancel]
  · change ρ (g * lift ρ ε x * r⁻¹) = _
    rw [map_mul,map_mul,map_inv,lift_image]

theorem bijective [Finite (rotations ρ ε)] :
    Function.Bijective (translate (ρ := ρ) g r h) := by
  apply Finite.injective_iff_bijective.mp
  intro x y eq
  have a : ρ g * x.val * (ρ r)⁻¹ = ρ g * y.val * (ρ r)⁻¹ := congrArg Subtype.val eq
  exact Subtype.ext (mul_left_cancel (mul_right_cancel a))

end rotations

structure SwappingUnit (τ : W →* (Ω ≃ₐ[R] Ω)) (ρ : W →* Y) (w : W) where
  u : Ω
  nz : u ≠ 0
  integral : IsIntegral R u
  inverse : IsIntegral R u⁻¹
  fixed : ∀ g, ρ g = 1 → τ g u = u
  neg : τ w u = -u

namespace SwappingUnit
open rotations
variable (U : SwappingUnit τ ρ w)

theorem same (a b : W) (e : ρ a = ρ b) : τ a U.u = τ b U.u := by
  have z := U.fixed (b⁻¹*a) (by rw [map_mul,map_inv,e,inv_mul_cancel])
  rw [← mul_inv_cancel_left b a,map_mul,AlgEquiv.mul_apply,z]

variable (ε) [Fintype (rotations ρ ε)]

def product : Ω := ∏ x : rotations ρ ε, τ (lift ρ ε x) U.u

theorem permute (g r : W) (h : ε g = ε r) :
    τ g (U.product ε) = ∏ x : rotations ρ ε, τ (lift ρ ε x) (τ r U.u) := by
  rw [product,map_prod]
  refine Fintype.prod_equiv (Equiv.ofBijective _ (bijective (ρ := ρ) g r h)) _ _ fun x => ?_
  rw [← AlgEquiv.mul_apply,← AlgEquiv.mul_apply,← map_mul,← map_mul]
  apply U.same
  rw [map_mul,map_mul,lift_image,lift_image]
  change ρ g * x.val = ρ g * x.val * (ρ r)⁻¹ * ρ r
  rw [inv_mul_cancel_right]

end SwappingUnit

end
end ACSP.TwoLines
