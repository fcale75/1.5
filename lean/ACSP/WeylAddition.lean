import ACSP.WeylInterchange

/-! # Addition of the parameters of two consecutive Weyl elements -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

theorem weyl_pair_x (s r : Kˣ) (t : K) :
    W i c s * W i c r * X i c t =
      X i c (s.val^2*(r.inv^2*t)) * (W i c s * W i c r) := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [conj_product,weyl_x,weyl_y,mul_neg,neg_neg]

theorem weyl_truncated (r : Kˣ) (t : K) :
    W i c r * X i c (t-r.val) = X i c r.val * Y i c (-r.inv) * X i c t := by
  rw [w_eq,mul_assoc _ (X i c r.val),← x_add,add_sub_cancel]

theorem weyl_expansion (p q s : Kˣ) (add : p.val + q.val = s.val) :
    W i c p * W i c q =
      X i c p.val * Y i c (-p.inv+s.inv) * W i c s * Y i c (s.inv + -q.inv) * X i c q.val := by
  rw [w_eq i c p,w_eq i c q,y_add,y_add]
  simp only [← mul_assoc]
  rw [mul_assoc _ (X i c p.val) (X i c q.val),← x_add,add,through_weyl i c s]
  simp only [← mul_assoc]

theorem weyl_add (p q s : Kˣ) (add : p.val + q.val = s.val) :
    W i c p * W i c q = W i c s * W i c (s*q/p) := by
  let r := s*q/p
  have a : -p.inv+s.inv = -(s.inv^2*r.val) := by
    simp only [r,Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,div_eq_mul_inv,Units.val_mul]
    field_simp
    rw [← add]
    ring
  have b : s.inv + -q.inv = -r.inv := by
    simp only [r,Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,div_eq_mul_inv,Units.val_mul]
    field_simp
    rw [← add]
    ring
  have d : s.val^2*(r.inv^2*(q.val-r.val)) = -p.val := by
    simp only [r,Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,div_eq_mul_inv,Units.val_mul]
    field_simp
    rw [← add]
    ring
  have e := mul_inv_eq_iff_eq_mul.mp (weyl_x i c s r.val)
  rw [weyl_expansion i c p q s add,a,b,mul_assoc (X i c p.val) _ (W i c s),← e]
  have f := weyl_pair_x i c s r (q.val-r.val)
  rw [d,x_inv] at f
  rw [inv_mul_eq_iff_eq_mul.mp f.symm]
  rw [mul_assoc (W i c s) (W i c r),weyl_truncated]
  simp only [mul_assoc]

end RankOne

end
end ACSP.Sp

