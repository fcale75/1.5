import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# An invariant frame of the square

A semilinear involution takes a basis to a basis. In a module with
one basis vector, interchanging the factors of a pure tensor does
nothing. Hence the tensor of a basis vector with its image is a
fixed basis of the square.
-/
namespace ACSP.Inversion.TensorFrame
open scoped TensorProduct
noncomputable section
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

def Generator (R : Type) [CommRing R] {P : Type} [AddCommGroup P] [Module R P]
    (x : P) : Prop := Function.Bijective (fun a : R => a • x)

theorem image {x : P} (basis : Generator R x) (σ : R →+* R)
    (inv : Function.Involutive σ) (s : P → P) (twice : Function.Involutive s)
    (semi : ∀ a z, s (a • z) = σ a • s z) : Generator R (s x) := by
  have eq : (fun a : R => a • s x) = s ∘ (fun b : R => b • x) ∘ σ := by
    funext a
    exact ((semi (σ a) x).trans (by rw [inv])).symm
  unfold Generator
  rw [eq]
  exact twice.bijective.comp (basis.comp inv.bijective)

theorem flip {x : P} (basis : Generator R x) (y : P) :
    y ⊗ₜ[R] x = x ⊗ₜ[R] y := by
  obtain ⟨a,rfl⟩ := basis.2 y
  exact TensorProduct.smul_tmul a x x

def trivialize (x : P) (h : Generator R x) : R ≃ₗ[R] P :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R P x) h

theorem product {x y : P} (hx : Generator R x) (hy : Generator R y)
    (μ : P ⊗[R] P ≃ₗ[R] Q) : Generator R (μ (x ⊗ₜ[R] y)) := by
  let e := ((TensorProduct.lid R R).symm.trans
    (TensorProduct.congr (trivialize x hx) (trivialize y hy))).trans μ
  have one : e 1 = μ (x ⊗ₜ[R] y) := by
    change μ (TensorProduct.congr (trivialize x hx) (trivialize y hy)
      ((1:R) ⊗ₜ[R] (1:R))) = _
    rw [TensorProduct.congr_tmul]
    change μ (((1:R) • x) ⊗ₜ[R] ((1:R) • y)) = _
    rw [one_smul,one_smul]
  have eq : (fun a : R => a • μ (x ⊗ₜ[R] y)) = e := by
    funext a
    rw [← one,← map_smul,smul_eq_mul,mul_one]
  unfold Generator
  rw [eq]
  exact e.bijective

theorem invariant {x : P} (basis : Generator R x) (σ : R →+* R)
    (inv : Function.Involutive σ) (s : P → P) (twice : Function.Involutive s)
    (semi : ∀ a z, s (a • z) = σ a • s z) (r : Q → Q)
    (μ : P ⊗[R] P ≃ₗ[R] Q) (act : ∀ y z, r (μ (y ⊗ₜ[R] z)) = μ (s y ⊗ₜ[R] s z)) :
    Generator R (μ (x ⊗ₜ[R] s x)) ∧ r (μ (x ⊗ₜ[R] s x)) = μ (x ⊗ₜ[R] s x) := by
  refine ⟨product basis (image basis σ inv s twice semi) μ,?_⟩
  rw [act,twice,flip basis]

end
end ACSP.Inversion.TensorFrame
