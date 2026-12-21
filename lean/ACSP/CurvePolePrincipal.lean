import ACSP.CurvePoleRing

/-! # A principal ideal from a torsion point -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {n : ℕ}

variable {a b : k}

abbrev idealAt (a b : k) := CoordinateRing.XYIdeal (E k).toAffine a (C b)

theorem principal (h : (E k).toAffine.Nonsingular a b)
    (kill : n • Point.some a b h = 0) :
    ∃ j : R k, j ≠ 0 ∧ idealAt a b ^ n = Ideal.span {j} := by
  have H := congrArg Point.toClass kill
  rw [map_nsmul,Point.toClass_zero,Point.toClass_some] at H
  let J := CoordinateRing.XYIdeal' (W := (E k).toAffine) h
  have hc : ClassGroup.mk (E k).toAffine.FunctionField (J ^ n) = 1 := by
    rw [map_pow]
    exact congrArg Additive.toMul H
  apply (ClassGroup.mk_eq_one_of_coe_ideal _).mp hc
  rw [Units.val_pow_eq_pow_val,FractionalIdeal.coeIdeal_pow]
  rfl

end
end ACSP.Inversion.HamiltonCurve.Pole
