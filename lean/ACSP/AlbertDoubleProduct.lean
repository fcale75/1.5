import ACSP.AlbertExponent

/-! # Detecting the quaternion summand by left multiplication

Write p(x) = (0,x). The product p(x)p(y) depends only on (star y)x.
The second component of p(x)(p(y)u) instead sees x(star y).
This distinguishes the two summands without using a classification of spin groups.
-/
namespace ACSP.Cayley.Double.Corner
open Hermitian QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F O D : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [DivisionRing D] [StarRing D] [Algebra F D] (C : Coordinates F D O)

def second (x : D) : O := C.pair.symm (0,x)

theorem pair_second (x : D) : C.pair (second C x) = (0,x) := C.pair.apply_symm_apply _

theorem second_conj (x : D) : star (second C x) = -second C x := by
  apply C.pair.injective
  simp [C.conj,pair_second]

theorem second_product (x y : D) :
    second C x * second C y = C.incl (C.c • (star y * x)) := by
  apply C.pair.injective
  simp [C.mul,pair_second,C.pair_incl]

variable [CharZero F] (B : QuaternionModel F D)

omit [CharZero F] in
include B in
theorem second_triple (x y : D) (u : O) :
    (C.pair (second C x * (second C y * u))).2 =
      C.c • ((x * star y) * (C.pair u).2) := by
  have sc (z : D) : star (C.c • z) = C.c • star z := by
    rw [Algebra.smul_def,star_mul,B.star_scalar,Algebra.smul_def,Algebra.commutes]
  simp [C.mul,pair_second,sc,mul_assoc]

include B in
theorem detect_first (nc : C.c ≠ 0) (u : O)
    (cond : ∀ x y : D, second C x * (second C y * u) =
      second C (star y * x) * (second C 1 * u)) :
    ∃ a : D, u = C.incl a := by
  let i : ℍ[F,B.a,B.b] := ⟨0,1,0,0⟩
  let j : ℍ[F,B.a,B.b] := ⟨0,0,1,0⟩
  let x := B.equiv.symm i
  let y := B.equiv.symm j
  have ne : x*y ≠ y*x := by
    intro h
    have q := congrArg imK (congrArg B.equiv h)
    simp [x,y,i,j] at q
    exact two_ne_zero (α := F) (by linear_combination q)
  have h := congrArg (fun z => (C.pair z).2) (cond x (star y))
  rw [second_triple C B,second_triple C B,star_star,star_one,mul_one] at h
  have z : (C.pair u).2 = 0 := by
    by_contra nz
    exact ne (mul_right_cancel₀ nz (smul_right_injective D nc h))
  refine ⟨(C.pair u).1,C.pair.injective ?_⟩
  rw [C.pair_incl]
  exact Prod.ext rfl z

end
end ACSP.Cayley.Double.Corner
