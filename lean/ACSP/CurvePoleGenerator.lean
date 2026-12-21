import ACSP.CurvePolePrincipal
import ACSP.CurvePoleSpecialization

/-! # The generator of the point ideal power has pole order n -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k}

def dx (a : k) := xx k - scalar k a
def dy (b : k) := yy k - scalar k b

omit [CharP k 2] in
theorem dx_eq (a : k) : dx a = incl k (X - C a) := by
  rw [map_sub]
  rfl

omit [CharP k 2] in
theorem dx_ne (a : k) : dx a ≠ 0 := by
  rw [dx_eq]
  exact CoordinateRing.XClass_ne_zero a

omit [CharP k 2] in
theorem ideal_eq (a b : k) : idealAt a b = Ideal.span {dx a,dy b} := by
  rw [dx_eq]
  unfold idealAt CoordinateRing.XYIdeal CoordinateRing.YClass
  rw [map_sub]
  rfl

theorem ideal_bar (a b : k) :
    Ideal.map (bar k) (idealAt a b) = idealAt a ((E k).toAffine.negY a b) := by
  rw [ideal_eq,ideal_eq,Ideal.map_span,Set.image_pair,dx_eq]
  have e : (E k).toAffine.negY a b = b-1 := by
    simp [Affine.negY,E,toAffine,CharTwo.neg_eq,sub_eq_add_neg]
  rw [e,dy,dy,map_sub (bar k) (yy k),show scalar k b = incl k (C b) from rfl,bar,
    subst_incl,subst_incl,subst_yy,map_sub (scalar k),map_one]
  change Ideal.span {incl k (X - C a), yy k + 1 - scalar k b} = _
  rw [show yy k + 1 - scalar k b = yy k - (scalar k b - 1) by ring]

theorem factor (h : (E k).toAffine.Nonsingular a b) {j : R k}
    (hj : idealAt a b ^ n = Ideal.span {j}) :
    Associated (bar k j * j) (dx a ^ n) := by
  have hb := congrArg (Ideal.map (bar k)) hj
  rw [Ideal.map_pow,ideal_bar,Ideal.map_span,Set.image_singleton] at hb
  rw [← Ideal.span_singleton_eq_span_singleton,← Ideal.span_singleton_mul_span_singleton,
    ← hb,← hj,← mul_pow]
  unfold idealAt
  rw [CoordinateRing.XYIdeal_neg_mul h,CoordinateRing.XIdeal,Ideal.span_singleton_pow,dx_eq]
  rfl

theorem order_dx (a : k) (n : ℕ) : order (dx a ^ n) = 2*n := by
  rw [dx_eq,← map_pow,order_incl,natDegree_pow,natDegree_X_sub_C,mul_one]

theorem order_generator (h : (E k).toAffine.Nonsingular a b) {j : R k}
    (hj : idealAt a b ^ n = Ideal.span {j}) : order j = n := by
  have as := factor h hj
  have hn := pow_ne_zero n (dx_ne a)
  have nz := mt as.eq_zero_iff.mp hn
  have le := order_mono as.dvd hn
  have ge := order_mono as.symm.dvd nz
  have eq := le_antisymm le ge
  rw [order_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),order_bar,order_dx] at eq
  omega

end
end ACSP.Inversion.HamiltonCurve.Pole
