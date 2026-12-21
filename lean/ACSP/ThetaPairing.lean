import ACSP.ThetaDefect

/-!
# Cartier duality in coordinates

The commutator is a unit e on the product of the kernel with itself.
Perfectness says that contraction in either variable surjects onto the
coordinate algebra. In the second variable it takes convolution to
multiplication. These properties suffice to turn a character into a
rational point of the kernel.
-/
namespace ACSP.Inversion
open TensorProduct
noncomputable section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

def contract (f : R →ₗ[k] k) : R ⊗[k] R →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap.comp (f.rTensor R)

@[simp] theorem contract_tmul (f : R →ₗ[k] k) (x y : R) :
    contract f (x ⊗ₜ[k] y) = f x • y := by
  simp [contract]

def second (g : R →ₗ[k] k) : R ⊗[k] R →ₗ[k] R :=
  (contract g).comp (TensorProduct.comm k R R).toLinearMap

theorem transpose (f g : R →ₗ[k] k) (a : R ⊗[k] R) :
    f (second g a) = g (contract f a) := by
  induction a using TensorProduct.inductionOn with
  | tmul x y => simp [second, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

def convolution (Δ : R →ₐ[k] R ⊗[k] R) (f g : R →ₗ[k] k) : R →ₗ[k] k :=
  g.comp ((contract f).comp Δ.toLinearMap)

structure PolarizationDuality (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  Δ : R →ₐ[k] R ⊗[k] R
  e : (R ⊗[k] R)ˣ
  left : Function.Surjective (fun f : R →ₗ[k] k => contract f e.val)
  right : Function.Surjective (fun g : R →ₗ[k] k => second g e.val)
  mul : ∀ f g, second (convolution Δ f g) e.val = second f e.val * second g e.val
  only : Subsingleton (R →ₐ[k] k)

namespace PolarizationDuality
variable (D : PolarizationDuality k R)

theorem point [Nontrivial R] (a : Rˣ) (h : D.Δ a.val = a.val ⊗ₜ[k] a.val) :
    ∃ p : R →ₐ[k] k, contract p.toLinearMap D.e.val = a.val := by
  obtain ⟨f,hf⟩ := D.left a.val
  change contract f D.e.val = a.val at hf
  have mul (x y : R) : f (x * y) = f x * f y := by
    obtain ⟨u,rfl⟩ := D.right x
    obtain ⟨v,rfl⟩ := D.right y
    dsimp only
    rw [← D.mul, transpose, transpose, transpose, hf]
    change v (contract u (D.Δ a.val)) = _
    rw [h, contract_tmul, map_smul, smul_eq_mul]
  have nz : ∃ x, f x ≠ 0 := by
    by_contra! all
    have zero : f = 0 := LinearMap.ext all
    apply a.ne_zero
    rw [← hf, zero]
    generalize D.e.val = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add _ _ hx hy => rw [map_add, hx, hy, add_zero]
  obtain ⟨x,hx⟩ := nz
  have one : f 1 = 1 := mul_right_cancel₀ hx (by rw [← mul, one_mul, one_mul])
  exact ⟨AlgHom.ofLinearMap f one mul,hf⟩

theorem trivial (a : Rˣ) (h : D.Δ a.val = a.val ⊗ₜ[k] a.val) : a = 1 := by
  apply Units.ext
  cases subsingleton_or_nontrivial R with
  | inl s => exact s.elim _ _
  | inr =>
    obtain ⟨x,hx⟩ := D.point a h
    obtain ⟨y,hy⟩ := D.point 1 (by rw [Units.val_one, map_one, Algebra.TensorProduct.one_def])
    rw [← hx, ← hy, D.only.elim x y]

end PolarizationDuality
end
end ACSP.Inversion
