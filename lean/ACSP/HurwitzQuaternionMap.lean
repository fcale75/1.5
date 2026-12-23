import ACSP.HurwitzOddLift

/-! # Two elements with the same square as their product give a map from Q₈ -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]
open QuaternionGroup
variable (x y : E) (e : x*x = y*y) (h : x*y*(x*y) = y*y)

include h in
theorem invert : x*y = y*x⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  exact mul_right_cancel ((mul_assoc (x*y) x y).trans h)

include e h in
theorem fourth : x^4 = 1 := by
  have t : x*x = (x*x)⁻¹ := by
    apply mul_left_cancel (a := y)
    calc
      y * (x*x) = (x*x) * y := by rw [e,mul_assoc]
      _ = y * (x*x)⁻¹ := by rw [mul_assoc,invert x y h,← mul_assoc,invert x y h,
        mul_assoc,mul_inv_rev]
  rw [show (4:ℕ) = 2+2 from rfl,pow_add,sq]
  exact mul_eq_one_iff_eq_inv.mpr t

include e h in
theorem cyclic_add (i j : ZMod 4) : x^(i+j).val = x^i.val * x^j.val := by
  rw [ZMod.val_add,← pow_add,← pow_mod_orderOf, Nat.mod_mod_of_dvd _
    (orderOf_dvd_of_pow_eq_one (fourth x y e h)),pow_mod_orderOf]

include e h in
theorem swap_power (i j : ZMod 4) :
    (x^i.val) * (y*x^j.val) = y*x^(j-i).val := by
  have ind (n : ℕ) : x^n * y = y * (x^n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,invert x y h,mul_assoc,
        ← mul_inv_rev,← pow_succ,pow_succ']
  rw [← mul_assoc,ind,mul_assoc]
  have eq := cyclic_add x y e h i (j-i)
  rw [add_sub_cancel] at eq
  exact congrArg (y * ·) (inv_mul_eq_iff_eq_mul.mpr eq)

def quaternionMap (e : x*x = y*y) (h : x*y*(x*y) = y*y) : QuaternionGroup 2 →* E :=
  MonoidHom.mk' (fun q => match q with
    | .a i => x^i.val
    | .xa i => y * x^i.val) (by
      rintro (i|i) (j|j)
      · exact cyclic_add x y e h i j
      · exact (swap_power x y e h i j).symm
      · exact (congrArg (y * ·) (cyclic_add x y e h i j)).trans (mul_assoc _ _ _).symm
      · change x^(((2:ℕ) : ZMod 4)+j-i).val = y*x^i.val*(y*x^j.val)
        rw [mul_assoc,swap_power x y e h,← mul_assoc,← e,← sq x,
          add_sub_assoc,cyclic_add x y e h]
        rfl)

end
end ACSP.Hurwitz.Multiplier
