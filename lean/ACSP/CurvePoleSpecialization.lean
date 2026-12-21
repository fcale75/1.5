import ACSP.CurvePoleRing

/-! # Evaluation at a point and the involution over the x-line -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {n : ℕ}

def substRing {S : Type} [CommRing S] (f : k[X] →+* S) (z : S)
    (h : z^2+z = f X ^ 3) : R k →+* S :=
  AdjoinRoot.lift (f := (E k).toAffine.polynomial) f z (by
    simp [Affine.polynomial,E,toAffine,h,eval₂_pow])

theorem subst_incl {S : Type} [CommRing S] (f : k[X] →+* S) (z : S)
    (h : z^2+z = f X ^ 3) (A : k[X]) : substRing f z h (incl k A) = f A :=
  AdjoinRoot.lift_of _

theorem subst_yy {S : Type} [CommRing S] (f : k[X] →+* S) (z : S)
    (h : z^2+z = f X ^ 3) : substRing f z h (yy k) = z :=
  AdjoinRoot.lift_root _

variable {a b : k}

def value (h : (E k).toAffine.Nonsingular a b) : R k →+* k :=
  substRing (evalRingHom a) b (by simpa using (equation a b).mp h.1)

theorem value_expr (h : (E k).toAffine.Nonsingular a b) (A B : k[X]) :
    value h (expr A B) = A.eval a + b * B.eval a := by
  rw [expr,map_add,map_mul,value,subst_incl,subst_incl,subst_yy]
  rfl

theorem value_x (h : (E k).toAffine.Nonsingular a b) : value h (xx k) = a := by
  rw [xx,value,subst_incl]
  simp

theorem value_y (h : (E k).toAffine.Nonsingular a b) : value h (yy k) = b :=
  subst_yy ..

theorem value_scalar (h : (E k).toAffine.Nonsingular a b) (c : k) :
    value h (scalar k c) = c := by
  change value h (incl k (C c)) = c
  rw [value,subst_incl]
  simp

variable [CharP k 2]

def bar (k : Type) [Field k] [CharP k 2] : R k →+* R k :=
  substRing (incl k) (yy k + 1) (by
    change (yy k + 1)^2 + (yy k + 1) = xx k ^ 3
    rw [← curve_eq]
    have two : (2 : R k) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (scalar k) (CharTwo.two_eq_zero (R := k))
    grind)

theorem order_bar (v : R k) : order (bar k v) = order v := by
  obtain ⟨A,B,rfl⟩ := represent v
  have h : bar k (expr A B) = expr (A+B) B := by
    rw [expr,expr,map_add,map_mul,bar,subst_incl,subst_incl,subst_yy,map_add]
    ring
  rw [h,order_expr,order_expr]
  congr 1
  unfold normPoly
  grind

end
end ACSP.Inversion.HamiltonCurve.Pole
