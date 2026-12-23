import ACSP.DihedralNullFrame

/-! # Positive complement of the null pair

Subtract a multiple of the first null vector to enter the given positive
hyperplane. This leaves the length unchanged.
-/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
namespace UnitPair
variable (P : H.UnitPair)
open Isotropic QuaternionModel
variable {F : Type} [Field F] [CharZero F] [Algebra F D]
    {σ : F →+* ℝ} {u : V} {a : F} (sig : Signature H σ u a)
    {z : V}

include sig in
omit [CharZero F] in
theorem null_not_perp {x : V} (nx : x ≠ 0) (x0 : H.h x x = 0) : H.h x u ≠ 0 := by
  intro h
  have t := sig.2.2.1 x nx h 0 (by rw [x0,map_zero])
  rw [map_zero] at t
  exact lt_irrefl _ t

include sig in
omit [CharZero F] in
theorem nondegenerate : Nondeg H := by
  intro x hx
  by_contra nx
  exact null_not_perp sig nx (hx x) (by rw [H.symm,hx,star_zero])

variable {P}
include sig in
theorem Partner.rescale (B : QuaternionModel F D) (sur : B.NormTheorem)
    (h : P.Partner z) {x : V} (nx : x ≠ 0) (xe : H.h x P.e = 0) (xz : H.h x z = 0) :
    Represented (H.h x x) := by
  have ne := null_not_perp sig P.e_ne P.null
  let c := H.h x u * (H.h P.e u)⁻¹
  let y := x - c • P.e
  have yu : H.h y u = 0 := by
    unfold y c
    rw [H.sub_left,H.mul,mul_assoc,inv_mul_cancel₀ ne,mul_one,sub_self]
  have ny : y ≠ 0 := by
    intro eq
    have eq' := sub_eq_zero.mp eq
    have t := xz
    rw [eq',H.mul,reverse h.dual,mul_one] at t
    exact nx (by rw [eq',t,zero_smul])
  have l : H.h y y = H.h x x := by
    unfold y
    rw [H.sub_right,H.mul_right,H.sub_left,H.sub_left,H.mul,H.mul,
      H.symm x P.e,xe,P.null,star_zero]
    simp
  rw [← l]
  exact Signature.rescale B sig sur y ny yu

end UnitPair

end
end ACSP.Hermitian.Form
