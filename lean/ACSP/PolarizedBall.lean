import ACSP.NegativeEigenspace

/-! # The ball as the space of polarized complex structures

Skew adjointness determines the coefficient of Jx − ix on the
negative line. The inverse map is continuous in the pointwise
topology since a single evaluation suffices to recover the line.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I


theorem determined (J : Structures) (v : Line)
    (e : J.val v.val = -ι • v.val) (x : V) : J.val x = operator v x := by
  have hx := eigen_scalar J v e (minusI_eigen J x)
  have eq : J.val x = minusI J x 0 • v.val + ι • x := sub_eq_iff_eq_add.mp hx
  have p := J.property.skew x v.val
  rw [eq,pair_add,pair_smul,self_height,pair_smul,e,pair_smul_right,
    map_neg,Complex.conj_I,neg_neg] at p
  have ne : (height v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (height_pos v).ne'
  have hc : minusI J x 0 = ι * (2 * pair x v.val / (height v : ℂ)) := by
    rw [← mul_div_assoc,eq_div_iff ne]
    linear_combination -p
  rw [eq,hc,operator,smul_add,mul_smul,add_comm]

theorem structureAt_lineOf (J : Structures) : structureAt (lineOf J) = J :=
  Subtype.ext (funext fun x => (determined J _ (lineOf_eigen J) x).symm)

theorem continuous_structureAt : Continuous structureAt := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  have p : Continuous (fun v : Line => pair x v.val) :=
    continuous_pair.comp (continuous_const.prodMk continuous_subtype_val)
  have h : Continuous (fun v : Line => (height v : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_form.comp continuous_subtype_val).neg
  change Continuous (fun v : Line => ι • (x + (2 * pair x v.val / (height v : ℂ)) • v.val))
  exact (continuous_const (y := ι)).smul ((continuous_const (y := x)).add
    (((continuous_const.mul p).div h fun v => Complex.ofReal_ne_zero.mpr
      (height_pos v).ne').smul continuous_subtype_val))

theorem continuous_lineOf : Continuous lineOf := by
  have h : Continuous (fun J : Structures => minusI J center) :=
    ((continuous_apply center).comp continuous_subtype_val).sub continuous_const
  apply Continuous.subtype_mk
  exact (((continuous_apply 0).comp h).inv₀ fun J => first_ne (minusI_negative J)).smul h

def polarizedBall : Line ≃ₜ Structures where
  toFun := structureAt
  invFun := lineOf
  left_inv := lineOf_structureAt
  right_inv := structureAt_lineOf
  continuous_toFun := continuous_structureAt
  continuous_invFun := continuous_lineOf

end
end ACSP.Picard.NegativeLines
