import ACSP.LocalHilbertPair

/-! # The six entries in the plane cocycle identity -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms
variable {K : Type} [Field K]

def factor (a b t : Kˣ) : C2 := pair (a/t) (b/t)

theorem pair_unit (a : Kˣ) : pair a 1 = 1 := (normSymbol_one _ _).mpr (Subgroup.one_mem _)

theorem factor_sum {a b t : Kˣ} (h : a.val + b.val = t.val) : factor a b t = 1 := by
  apply pair_sum
  rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,← add_div,h,div_self t.ne_zero]

theorem factor_opp {a b t : Kˣ} (h : a = -b) : factor a b t = 1 := by
  have eq : b/t = -(a/t) := by rw [h,neg_div,neg_neg]
  unfold factor
  rw [eq,pair_neg]

theorem factor_left [CharZero K] {a b t : Kˣ} (h : a = t) : factor a b t = 1 := by
  rw [factor,h,div_self',pair_symm,pair_unit]

theorem factor_right {a b t : Kˣ} (h : b = t) : factor a b t = 1 := by
  rw [factor,h,div_self',pair_unit]

variable [CharZero K] [Bilinear K]

theorem pair_mul (a b c : Kˣ) : pair (a*b) c = pair a c * pair b c := by
  rw [pair_symm,Bilinear.right,pair_symm c a,pair_symm c b]

omit [Bilinear K] [CharZero K] in
theorem pair_inv (a b : Kˣ) : pair a⁻¹ b = pair a b := by
  have e : a⁻¹ = a * (a⁻¹)^2 := by rw [sq,← mul_assoc,mul_inv_cancel,one_mul]
  exact (congrArg (fun x => pair x b) e).trans (pair_change _ _ _)

omit [Bilinear K] in
theorem pair_inv_right (a b : Kˣ) : pair a b⁻¹ = pair a b := by
  rw [pair_symm,pair_inv,pair_symm]

theorem cancel_sign (x : C2) : x*x = 1 := by revert x; decide
theorem cancel_sign_mul (x y : C2) : x*(x*y) = y := by rw [← mul_assoc,cancel_sign,one_mul]

set_option maxHeartbeats 1000000 in
theorem six (a b c d e f : Kˣ) :
    factor a b d * factor d c f =
      factor b c e * factor a e f * factor (a*c) (b*f) (d*e) := by
  simp only [factor,div_eq_mul_inv,Bilinear.right,pair_inv_right,
    pair_symm,mul_comm,mul_left_comm,mul_assoc,cancel_sign_mul]

end
end ACSP.Kubota
