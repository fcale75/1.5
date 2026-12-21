import ACSP.SphericalEigenline

/-! # The quadratic relation on all upper unipotent invariant functionals -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P k A X : Type} [Field P] [Field k] [Group A] [AddCommGroup X] [Module k X]
    {U : Subgroup A} {O : Subring P} {σ : A →* X ≃ₗ[k] X} {i : GL (Fin 2) P →* A}

local notation "τ" => σ.comp i
local notation "δ" => scaling P
variable (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (val : ∀ t : P, t ∈ O ∨ t⁻¹ ∈ O)
    (split : ∀ g : A, ∃ m : GL (Fin 2) P, ∃ a : A,
      g = i m * a ∧ ∀ h, Commute a (i h))
    {x : X} (nx : x ≠ 0) (fixed : ∀ g, integralGL O g → σ (i g) x = x)

variable {κ : Type} [Fintype κ] {π : Pˣ} {b : κ → O} {a c : k}
    (eig : ∑ t : Option κ, σ (i (rep b t * dilation π)) x = a • x)
    (cent : ∀ y, σ (i (GeneralLinearGroup.scalar (Fin 2) π)) y = c • y)

include irr val split nx fixed in
theorem unit_fixed {f : X →ₗ[k] k} (hf : invariant (τ) f)
    {u : Pˣ} (hu : u.val ∈ O) (hv : u.inv ∈ O) (y : X) :
    f (σ (i (δ u)) y) = f y := by
  let R : (Pˣ → k) →ₗ[k] k := (1:k) • LinearMap.proj u - (1:k) • LinearMap.proj 1
  have test (l : X →ₗ[k] k) (_ : invariant (τ) l) :
      R (fun t => l (σ (i (δ t)) x)) = 0 := by
    simp only [R,one_smul,LinearMap.sub_apply,LinearMap.proj_apply]
    rw [fixed _ (scaling_integral hu hv),map_one,map_one,map_one]
    exact sub_self _
  have e := transfer irr val split nx fixed R test f hf y
  simp only [R,one_smul,LinearMap.sub_apply,LinearMap.proj_apply] at e
  rw [sub_eq_zero,map_one,map_one,map_one] at e
  exact e

include fixed eig cent in
theorem relation_at_generator (f : X →ₗ[k] k) (hf : invariant (τ) f) :
    (Fintype.card κ : k) * f (σ (i (δ π)) x) + c * f (σ (i (δ π⁻¹)) x) = a * f x := by
  have e := congrArg f (affine_relation (ρ := τ) fixed eig)
  have h (t : κ) : f ((τ) (shear (b t).val * dilation π) x) = f (σ (i (δ π)) x) := by
    rw [map_mul (τ),LinearEquiv.mul_apply,hf _ _]
    rfl
  rw [map_add,affine_apply,map_sum,map_smul,smul_eq_mul] at e
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  rw [map_mul (τ),LinearEquiv.mul_apply] at e
  have eq (y) : (τ) (GeneralLinearGroup.scalar (Fin 2) π) y = c • y := cent y
  rw [eq,map_smul,smul_eq_mul] at e
  rw [map_inv (δ)]
  exact e

include irr val split nx fixed eig cent in
theorem quadratic {f : X →ₗ[k] k} (hf : invariant (τ) f) (y : X) :
    (Fintype.card κ : k) * f (σ (i (δ π)) (σ (i (δ π)) y)) + c * f y =
      a * f (σ (i (δ π)) y) := by
  let R : (Pˣ → k) →ₗ[k] k :=
    (Fintype.card κ : k) • LinearMap.proj π + c • LinearMap.proj π⁻¹ - a • LinearMap.proj 1
  have test (l : X →ₗ[k] k) (hl : invariant (τ) l) :
      R (fun t => l (σ (i (δ t)) x)) = 0 := by
    change (Fintype.card κ : k) * l (σ (i (δ π)) x) +
      c * l (σ (i (δ π⁻¹)) x) - a * l (σ (i (δ 1)) x) = 0
    rw [relation_at_generator fixed eig cent l hl,map_one,map_one,map_one]
    exact sub_self _
  let u := σ (i (δ π)) y
  have e := transfer irr val split nx fixed R test f hf u
  change (Fintype.card κ : k) * f (σ (i (δ π)) u) +
    c * f (σ (i (δ π⁻¹)) u) - a * f (σ (i (δ 1)) u) = 0 at e
  have h : σ (i (δ π⁻¹)) u = y := by
    unfold u
    rw [← LinearEquiv.mul_apply,← map_mul,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,map_one]
    rfl
  rw [sub_eq_zero,h,map_one,map_one,map_one] at e
  exact e

end
end ACSP.ClassSet.Neighbor
