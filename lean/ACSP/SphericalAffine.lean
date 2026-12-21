import ACSP.SphericalShear

/-! # The affine part of the spherical operator -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil Filter
noncomputable section
variable {P k X : Type} [Field P] [Field k] [AddCommGroup X] [Module k X]
    {O : Subring P} (ρ : GL (Fin 2) P →* X ≃ₗ[k] X)

variable {κ : Type} [Fintype κ] (π : Pˣ) (b : κ → O)
local notation "z" => GeneralLinearGroup.scalar (Fin 2) π

def affinePart : Module.End k X := ∑ t, (ρ (shear (b t).val * dilation π)).toLinearMap

theorem affine_apply (x : X) :
    affinePart ρ π b x = ∑ t, ρ (shear (b t).val * dilation π) x := by
  rw [affinePart,LinearMap.sum_apply]
  rfl

local notation "D" => ρ (dilation π)
local notation "T" => affinePart ρ π b

theorem affine_shear (u : P) (x : X) :
    T (ρ (shear u) x) = ρ (shear (π.val*u)) (T x) := by
  rw [affine_apply,affine_apply,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,mul_assoc,
    dilate_shear,← mul_assoc,← mul_assoc,← shear_add,← shear_add,add_comm]

theorem affine_power (n : ℕ) (u : P) (x : X) :
    (T ^ n) (ρ (shear u) x) = ρ (shear (π.val^n*u)) ((T ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (T),Module.End.mul_apply,ih,affine_shear,pow_succ',mul_assoc,Module.End.mul_apply]

variable {ρ π b} {x : X} {a : k}
    (fixed : ∀ g, integralGL O g → ρ g x = x)
    (eig : ∑ t : Option κ, ρ (rep b t * dilation π) x = a • x)

include fixed eig in
theorem affine_relation :
    T x + ρ (z * (dilation π)⁻¹) x = a • x := by
  have w := fixed _ (integral_interchange O)
  have e : ρ (z * (dilation π)⁻¹) x = ρ (rep b none * dilation π) x := by
    rw [← swap_dilation,map_mul ρ (_ * _) _,LinearEquiv.mul_apply,w]
    rfl
  rw [e,affine_apply,add_comm]
  rw [Fintype.sum_option] at eig
  exact eig

include fixed eig in
theorem affine_square {c : k} (cent : ∀ y, ρ z y = c • y) :
    (T ^ 2) x + ((Fintype.card κ : k) * c) • x = a • T x := by
  have h := congrArg (affinePart ρ π b) (affine_relation fixed eig)
  have e (t : κ) : ρ (shear (b t).val * dilation π) (ρ (z * (dilation π)⁻¹) x) = c • x := by
    rw [map_mul ρ z _,LinearEquiv.mul_apply,cent,map_smul,
      ← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_right,
      fixed _ (shear_integral (b t).property)]
  rw [map_add,map_smul,affine_apply ρ π b (ρ _ x)] at h
  simp only [e,Finset.sum_const,Finset.card_univ] at h
  rw [sq,Module.End.mul_apply,mul_smul,Nat.cast_smul_eq_nsmul]
  exact h

end
end ACSP.ClassSet.Neighbor
