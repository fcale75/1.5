import ACSP.LinePolarization

/-! # Recovering a negative line from a polarized complex structure

Apply J − i to the fixed negative vector (1,0,−1). Positivity excludes
zero. All nonzero vectors in the −i eigenspace have nonzero first
coordinate, so this one vector spans the eigenspace.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I


def minusI (J : Structures) (x : V) := J.val x - ι • x

theorem minusI_eigen (J : Structures) (x : V) :
    J.val (minusI J x) = -ι • minusI J x := by
  rw [minusI,J.property.linear.map_sub,J.property.square,J.property.linear.map_smul,
    neg_smul,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

theorem eigen_negative (J : Structures) {u : V} (hu : u ≠ 0)
    (e : J.val u = -ι • u) : form u < 0 := by
  have h := J.property.positive u hu
  rw [e,pair_smul,neg_mul,Complex.neg_im,Complex.I_mul_im] at h
  exact neg_pos.mp h

theorem eigen_scalar (J : Structures) (v : Line) (e : J.val v.val = -ι • v.val)
    {u : V} (f : J.val u = -ι • u) : u = u 0 • v.val := by
  apply sub_eq_zero.mp
  by_contra ne
  have h : J.val (u - u 0 • v.val) = -ι • (u - u 0 • v.val) := by
    rw [J.property.linear.map_sub,J.property.linear.map_smul,f,e,
      smul_sub,smul_comm (u 0)]
  apply first_ne (eigen_negative J ne h)
  simp [v.property.1]

theorem minusI_negative (J : Structures) : form (minusI J center) < 0 := by
  apply eigen_negative J _ (minusI_eigen J center)
  intro e
  have h := J.property.positive center (fun z => first_ne center_mem.2 (by rw [z]; rfl))
  unfold minusI at e
  rw [sub_eq_zero.mp e,pair_smul,Complex.I_mul_im] at h
  exact center_mem.2.not_ge h.le

def lineOf (J : Structures) : Line := normalize _ (minusI_negative J)

theorem lineOf_eigen (J : Structures) : J.val (lineOf J).val = -ι • (lineOf J).val := by
  change J.val ((minusI J center 0)⁻¹ • minusI J center) =
    -ι • ((minusI J center 0)⁻¹ • minusI J center)
  rw [J.property.linear.map_smul,minusI_eigen,smul_comm]

theorem operator_eigen (v : Line) : operator v v.val = -ι • v.val := by
  have ne : (height v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (height_pos v).ne'
  rw [operator,self_height, mul_neg, neg_div, mul_div_cancel_right₀ _ ne,
    neg_smul,two_smul,← sub_eq_add_neg, sub_add_cancel_left,smul_neg,neg_smul]

theorem lineOf_structureAt (v : Line) : lineOf (structureAt v) = v := by
  apply normalize_unique _ _ _ (minusI (structureAt v) center 0)
  exact (eigen_scalar (structureAt v) v (operator_eigen v) (minusI_eigen _ _)).symm

end
end ACSP.Picard.NegativeLines
