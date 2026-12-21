import ACSP.BinarySplit
import ACSP.QuaternionPivot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A quaternion algebra with zero divisors splits

The equation x² − a y² = b (z² − a w²) gives b as a binary norm
by division, unless a is already a square. In that case every b
is a difference of two squares.
-/
namespace ACSP.Arithmetic.BinarySplit
open Hermitian QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {P D : Type} [Field P] [CharZero P] {a b : P}

theorem anisotropic (na : a ≠ 0) (h : ¬ ∃ u v : P, u^2 - a*v^2 = b)
    (x y : P) (e : x^2 - a*y^2 = 0) : x = 0 ∧ y = 0 := by
  by_cases ny : y = 0
  · simp [ny] at e
    exact ⟨e,ny⟩
  have nx : x ≠ 0 := by
    intro eq
    simp [eq,na,ny] at e
  exfalso
  apply h
  refine ⟨(b+1)/2, (b-1)*y/(2*x), ?_⟩
  have ax := sub_eq_zero.mp e
  rw [div_pow,div_pow,mul_pow,mul_pow,mul_div_assoc',← mul_assoc, mul_comm a, mul_assoc,← ax]
  field_simp
  ring

theorem no_zero_norm (na : a ≠ 0) (h : ¬ ∃ u v : P, u^2 - a*v^2 = b)
    (q : ℍ[P,a,b]) (eq : q * star q = 0) : q = 0 := by
  have e : q.re^2 - a*q.imI^2 = b * (q.imJ^2 - a*q.imK^2) := by
    have hx := congrArg QuaternionAlgebra.re eq
    simp only [re_mul,re_star,imI_star,imJ_star,imK_star,re_zero] at hx
    linear_combination hx
  by_cases nz : q.imJ^2 - a*q.imK^2 = 0
  · rw [nz,mul_zero] at e
    obtain ⟨x,y⟩ := anisotropic na h _ _ e
    obtain ⟨z,w⟩ := anisotropic na h _ _ nz
    exact QuaternionAlgebra.ext x y z w
  exfalso
  apply h
  refine ⟨(q.re*q.imJ - a*q.imI*q.imK)/(q.imJ^2 - a*q.imK^2),
    (q.imI*q.imJ - q.re*q.imK)/(q.imJ^2 - a*q.imK^2),?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,div_eq_iff (pow_ne_zero _ nz)]
  linear_combination (q.imJ^2 - a*q.imK^2) * e

variable [Ring D] [StarRing D] [Algebra P D]

theorem norm_or_division (B : QuaternionModel P D) (na : B.a ≠ 0) :
    (∃ u v : P, u^2 - B.a*v^2 = B.b) ∨ NoZeroDivisors D := by
  apply or_iff_not_imp_left.mpr
  intro h
  constructor
  intro x y e
  by_cases nx : x = 0
  · exact Or.inl nx
  have unit : IsUnit x := by
    apply B.unit_of_norm
    intro z
    apply nx
    apply B.equiv.injective
    rw [map_zero]
    apply no_zero_norm na h
    rw [← B.conj,← map_mul,z,map_zero]
  exact Or.inr (unit.mul_left_cancel (e.trans (mul_zero _).symm))

end
end ACSP.Arithmetic.BinarySplit
