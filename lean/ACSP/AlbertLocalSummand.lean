import ACSP.AlbertCornerRegular

/-! # The quaternionic summand at a split or division place

The commutator of the two standard generators is invertible even when
the quaternion algebra is a matrix algebra. This is the cancellation
needed to detect which summand contains a given entry.
-/
namespace ACSP.Cayley.Double.Corner.Local
open Hermitian QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F O D : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [Ring D] [StarRing D] [Algebra F D] (C : Coordinates F D O)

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
theorem detect_first (ha : B.a ≠ 0) (hb : B.b ≠ 0) (nc : C.c ≠ 0) (u : O)
    (cond : ∀ x y : D, second C x * (second C y * u) =
      second C (star y * x) * (second C 1 * u)) :
    ∃ a : D, u = C.incl a := by
  let i : ℍ[F,B.a,B.b] := ⟨0,1,0,0⟩
  let j : ℍ[F,B.a,B.b] := ⟨0,0,1,0⟩
  let x := B.equiv.symm i
  let y := B.equiv.symm j
  let c := x*y - y*x
  have nz : c * star c ≠ 0 := by
    intro h
    have q := congrArg re (congrArg B.equiv h)
    simp [c,x,y,i,j,B.conj,ha,hb] at q
    norm_num at q
  have unit := B.scalar c nz
  have h := congrArg (fun z => (C.pair z).2) (cond x (star y))
  rw [second_triple C B,second_triple C B,star_star,star_one,mul_one] at h
  have z : (C.pair u).2 = 0 := by
    apply unit.mul_left_cancel
    rw [mul_zero,(B.comm c).eq,mul_assoc]
    suffices eq : c * (C.pair u).2 = 0 by rw [eq,mul_zero]
    rw [show c = x*y-y*x from rfl,sub_mul,sub_eq_zero]
    exact smul_right_injective D nc h
  refine ⟨(C.pair u).1,C.pair.injective ?_⟩
  rw [C.pair_incl]
  exact Prod.ext rfl z

end
end ACSP.Cayley.Double.Corner.Local
