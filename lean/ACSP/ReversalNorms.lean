import ACSP.ReversingScalars

/-!
# Reversal on two orthogonal lines

For the positive target 1/n the reduced norm theorem for
(-m/n,-k) gives n x² + m y² + k (n z² + m w²) = 1.
Here k is the ratio of the two lengths. It can have either sign.
-/
namespace ACSP.Hermitian
open QuaternionModel
open scoped Quaternion
noncomputable section

/-- The totally positive part of the reduced norm theorem,
uniformly for all quaternion algebras over the given field. -/
def PositiveNorms (F : Type) [Field F] : Prop :=
  ∀ a b : F, a ≠ 0 → b ≠ 0 → ∀ t : F, t ≠ 0 → (∀ σ : F →+* ℝ, 0 < σ t) →
    ∃ x y z w : F, (x^2 - a*y^2) - b*(z^2 - a*w^2) = t

variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}

theorem PositiveNorms.model (norms : PositiveNorms F) (hd : B.definite) (σ : F →+* ℝ) :
    B.NormTheorem := by
  have na := (map_ne_zero σ).mp (hd σ).1.ne
  have nb := (map_ne_zero σ).mp (hd σ).2.ne
  intro t nt pos
  obtain ⟨x,y,z,w,e⟩ := norms B.a B.b na nb t nt pos
  refine ⟨B.equiv.symm ⟨x,y,z,w⟩,?_⟩
  rw [nrd_formula,AlgEquiv.apply_symm_apply]
  change x^2 + -B.a * y^2 + -B.b * z^2 + -B.a * -B.b * w^2 = t
  linear_combination e

namespace Reversal

structure Coefficients (u : D) (k : F) where
  a : D
  b : D
  c : D
  d : D
  au : a*u = star u*a
  bu : b*u = star u*b
  cu : c*u = star u*c
  du : d*u = star u*d
  norm : a * star a + algebraMap F D k * (b * star b) = 1
  norm' : d * star d + algebraMap F D k * (c * star c) = 1
  cross : a * star c = b * star d

theorem coefficients [CharZero F] (norms : PositiveNorms F) (hd : B.definite)
    {u : D} (ne : u ≠ star u) {k : F} (nk : k ≠ 0) : Nonempty (Coefficients u k) := by
  obtain ⟨p,q,h⟩ := perpendicular B ne
  have np : B.nrd p ≠ 0 := B.nrd_ne_zero (Units.mk0 p h.np)
  have nq : B.nrd q ≠ 0 := B.nrd_ne_zero (Units.mk0 q h.nq)
  have pos (σ : F →+* ℝ) : 0 < σ (B.nrd p)⁻¹ := by
    rw [map_inv₀]
    exact inv_pos.mpr (B.positive_norm hd (Units.mk0 p h.np) σ)
  obtain ⟨x,y,z,w,e⟩ := norms (-(B.nrd q)/(B.nrd p)) (-k)
    (div_ne_zero (neg_ne_zero.mpr nq) np) (neg_ne_zero.mpr nk) _ (inv_ne_zero np) pos
  have sum : x^2*B.nrd p + y^2*B.nrd q + k*(z^2*B.nrd p + w^2*B.nrd q) = 1 := by
    field_simp at e
    linear_combination e
  refine ⟨combination p q x y,combination p q z w,combination p q z (-w),
    combination p q x (-y),intertwine h _ _,intertwine h _ _,intertwine h _ _,
    intertwine h _ _,?_,?_,?_⟩
  · rw [combination_norm B h,combination_norm B h,← map_mul,← map_add,sum,map_one]
  · rw [combination_norm B h,combination_norm B h,neg_sq,neg_sq,← map_mul,← map_add,sum,map_one]
  rw [pure B h,pure B h,mul_neg,mul_neg,cross h]

end Reversal
end
end ACSP.Hermitian
