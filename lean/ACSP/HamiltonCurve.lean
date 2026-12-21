import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.CharP.Two
import ACSP.ThetaPairing

/-!
# The curve used for the Hamilton algebra

On Y² + Y = X³ in characteristic two, negation changes Y to Y + 1.
There is no nonzero point of order two, even after passing to a power
of the curve and then through an isogeny of odd degree.
-/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve TensorProduct
open scoped Classical
noncomputable section

def E (k : Type) [Field k] : WeierstrassCurve k := ⟨0,0,1,0,0⟩

variable {k : Type} [Field k]

theorem equation (x y : k) : (E k).toAffine.Equation x y ↔ y^2 + y = x^3 := by
  simp [Affine.equation_iff, E, toAffine]

variable [CharP k 2]

theorem discriminant : (E k).Δ = 1 := by
  have t : (27 : k) = 1 := by
    rw [show (27:k) = 13 * 2 + 1 by ring, CharTwo.two_eq_zero, mul_zero, zero_add]
  simp [E, Δ, b₂, b₄, b₆, t, CharTwo.neg_eq]

instance : (E k).IsElliptic := (isElliptic_iff _).mpr (by rw [discriminant]; exact isUnit_one)

abbrev Points (k : Type) [Field k] := (E k).toAffine.Point

theorem two (x : Points k) (h : x + x = 0) : x = 0 := by
  have n : -x = x := neg_eq_of_add_eq_zero_left h
  cases x with
  | zero => rfl
  | some a b p =>
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at n
    have eq : b + 1 = b := by
      simpa [Affine.negY, E, toAffine, sub_eq_add_neg, CharTwo.neg_eq] using n.2
    exact (one_ne_zero (add_left_cancel (eq.trans (add_zero b).symm))).elim

variable {A I : Type} [AddCommGroup A]

/-- The two homomorphisms come from the isogeny and a multiple of its
inverse with odd denominator. -/
structure OddIsogeny (k I A : Type) [Field k] [AddCommGroup A] where
  toPower : A →+ (I → Points k)
  fromPower : (I → Points k) →+ A
  degree : ℕ
  odd : Odd degree
  composite : ∀ x, fromPower (toPower x) = degree • x

namespace OddIsogeny
variable (q : OddIsogeny k I A)

include q in
theorem no_two (x : A) (h : x + x = 0) : x = 0 := by
  have hx : q.toPower x = 0 := by
    funext i
    exact two _ (congrFun ((map_add q.toPower x x).symm.trans
      ((congrArg q.toPower h).trans (map_zero _))) i)
  have eq := q.composite x
  obtain ⟨n,hn⟩ := q.odd
  rw [hx, map_zero, hn, mul_comm 2 n, add_smul, mul_smul, two_smul, h, smul_zero, one_smul, zero_add] at eq
  exact eq.symm

include q in
theorem no_two_power (c : ℕ) (x : A) (h : (2^c : ℕ) • x = 0) : x = 0 := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    apply ih
    apply q.no_two
    rwa [pow_succ', mul_smul, two_smul] at h

include q in
theorem kernel_points {R : Type} [CommRing R] [Algebra k R] (c : ℕ)
    (ι : (R →ₐ[k] k) ↪ A) (killed : ∀ p, (2^c : ℕ) • ι p = 0) :
    Subsingleton (R →ₐ[k] k) :=
  ⟨fun x y => ι.injective ((q.no_two_power c _ (killed x)).trans
    (q.no_two_power c _ (killed y)).symm)⟩

end OddIsogeny
end
end ACSP.Inversion.HamiltonCurve
