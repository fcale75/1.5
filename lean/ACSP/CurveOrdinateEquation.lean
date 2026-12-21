import ACSP.CurveOddDenominator

/-! # The equation for the change in the ordinate -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

open Abscissa

def offset {S : Type} [CommRing S] (x a b d u : S) := d*u + x*a*(a+x*b)

theorem offset_eq {a b c d u v : k[X]} (h : Pair X a b c d u v) :
    offset X a b d u ^ 2 + b^2 * offset X a b d u = b * (a^3 + X^3*b^3) := by
  obtain ⟨l,m,r⟩ := h
  have cross : (d*u)^2 + b^2*(d*u) = ((X*a)^2+(a+X*b)*b)*(a+X*b)^2 := by
    rw [← m,← l,← r]
    grind
  unfold offset
  grind

omit [CharP k 2] in
theorem offset_divide {s a w : k[X]} (nz : s ≠ 0)
    (e : w^2 + (s^2)^2*w = s^2 * (a^3 + X^3*(s^2)^3)) :
    ∃ r : k[X], w = s*r ∧ r^2+s^3*r = a^3+X^3*s^6 := by
  have dv : s^2 ∣ w^2 := by
    refine ⟨a^3 + X^3*(s^2)^3 - s^2*w,?_⟩
    linear_combination e
  obtain ⟨r,eq⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dv
  refine ⟨r,eq,?_⟩
  rw [eq] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  linear_combination e

omit [CharP k 2] in
theorem offset_degree {s a r : k[X]} (deg : a.natDegree = n)
    (d : 2*s.natDegree+1 = n) (eq : r^2 + s^3*r = a^3+X^3*s^6) :
    2*r.natDegree < 3*n := by
  have bound : 2*r.natDegree ≤ 3*n := by
    by_contra! bad
    have lt : (s^3*r).natDegree < (r^2).natDegree := by
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_pow,natDegree_pow]
      omega
    have e := natDegree_add_eq_left_of_natDegree_lt lt
    rw [eq,natDegree_pow] at e
    have le := natDegree_add_le (a^3) (X^3*s^6)
    have b := natDegree_mul_le (p := (X : k[X])^3) (q := s^6)
    rw [natDegree_X_pow,natDegree_pow] at b
    rw [natDegree_pow] at le
    omega
  omega

end
end ACSP.Inversion.HamiltonCurve.Pole
