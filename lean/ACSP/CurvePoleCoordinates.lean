import ACSP.CurvePoleTransfer

/-! # The translated coordinates and their orders at infinity -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k}

theorem ring_two (k : Type) [Field k] [CharP k 2] : (2 : R k) = 0 := by
  simpa only [map_ofNat,map_zero] using congrArg (scalar k) (CharTwo.two_eq_zero (R := k))

def numX (a : k) (r t : R k) := t^2 + dx a * r^2
def numY (a b : k) (r t : R k) :=
  t * (numX a r t + scalar k a * r^2) + (scalar k b + 1) * r^3

theorem diff_eq (h : (E k).toAffine.Nonsingular a b) :
    dy b ^ 2 + dy b = xx k ^ 3 - scalar k a ^ 3 := by
  have e := congrArg (scalar k) ((equation _ _).mp h.1)
  rw [map_add,map_pow,map_pow] at e
  have := curve_eq k
  have := ring_two k
  unfold dy
  grind

theorem numX_eq (h : (E k).toAffine.Nonsingular a b) :
    numX a (dx a) (dy b) - scalar k a * dx a ^ 2 =
      dy b + scalar k a ^ 2 * dx a := by
  have e := diff_eq h
  have t := ring_two k
  unfold numX dx
  grind

theorem numY_eq (h : (E k).toAffine.Nonsingular a b) :
    numY a b (dx a) (dy b) - scalar k b * dx a ^ 3 =
      dy b + scalar k a ^ 2 * dx a * dy b + scalar k a * xx k * dx a := by
  have e := diff_eq h
  have t := ring_two k
  have l := numX_eq h
  unfold numY
  unfold dx at *
  grind

theorem leadX (h : (E k).toAffine.Nonsingular a b) :
    leading a 2 (numX a (dx a) (dy b)) a := by
  right
  rw [numX_eq h]
  apply lt_of_le_of_lt (order_add (order_dy _) _) (by decide)
  refine (order_prod _ _).trans ?_
  rw [order_pow,order_scalar,dx_order]
  decide

theorem leadY (h : (E k).toAffine.Nonsingular a b) :
    leading a 3 (numY a b (dx a) (dy b)) b := by
  right
  rw [numY_eq h]
  have x : order (xx k) = 2 := by rw [xx,order_incl,natDegree_X,mul_one]
  have s := order_scalar a
  have p := order_pow (scalar k a) 2
  have q := dx_order a
  have r := order_dy b
  refine lt_of_le_of_lt (order_add (order_add (r.trans (show 3 ≤ 5 by decide)) ?_) ?_) (by decide)
  · have l := order_prod (scalar k a ^ 2) (dx a)
    exact (order_prod _ _).trans (by omega)
  · have l := order_prod (scalar k a) (xx k)
    exact (order_prod _ _).trans (by omega)

end
end ACSP.Inversion.HamiltonCurve.Pole
