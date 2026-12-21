import ACSP.MilnorHilbert

/-! # The six-term calculation before taking Hilbert symbols -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

theorem left_unit (x : Kˣ) : symbol 1 x = 0 := by
  have h := symbol_left 1 1 x
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem right_unit (x : Kˣ) : symbol x 1 = 0 := by
  have h := symbol_right x 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem right_inv (x y : Kˣ) : symbol x y⁻¹ = -symbol x y :=
  eq_neg_of_add_eq_zero_left (by rw [← symbol_right,inv_mul_cancel,right_unit])

theorem opposite (a : Kˣ) : symbol a (-a) = 0 := by
  by_cases h : a = 1
  · rw [h,left_unit]
  have ha : a.val ≠ 1 := fun e => h (Units.ext e)
  let u := Units.mk0 (1-a.val) (sub_ne_zero.mpr (Ne.symm ha))
  have hu : symbol a u = 0 := steinberg (by change a.val + (1-a.val) = 1; ring)
  have e : (a⁻¹).val + (u / -a).val = 1 := by
    rw [Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,Units.val_neg]
    change a.val⁻¹ + (1-a.val) / -a.val = 1
    field_simp
    ring
  have k := steinberg e
  rw [inverse_symbol,div_eq_mul_inv,symbol_right,right_inv,hu,zero_add,neg_neg] at k
  exact k

theorem skew (a b : Kˣ) : symbol a b = -symbol b a := by
  have h := opposite (a*b)
  rw [symbol_left] at h
  have l : symbol a (-(a*b)) = symbol a b := by
    rw [← neg_mul,symbol_right,opposite,zero_add]
  have r : symbol b (-(a*b)) = symbol b a := by
    rw [← mul_neg,symbol_right,opposite,add_zero]
  rw [l,r] at h
  exact eq_neg_of_add_eq_zero_left h

def ratio (a b t : Kˣ) := symbol (a/t) (b/t)

theorem ratio_left {a b t : Kˣ} (h : a = t) : ratio a b t = 0 :=
  by rw [ratio,h,div_self',left_unit]

theorem ratio_right {a b t : Kˣ} (h : b = t) : ratio a b t = 0 :=
  by rw [ratio,h,div_self',right_unit]

theorem ratio_opp {a b t : Kˣ} (h : a = -b) : ratio a b t = 0 := by
  have e : b/t = -(a/t) := by rw [h,neg_div,neg_neg]
  rw [ratio,e,opposite]

theorem ratio_sum {a b t : Kˣ} (h : a.val + b.val = t.val) : ratio a b t = 0 := by
  apply steinberg
  rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,← add_div,h,div_self t.ne_zero]

set_option maxHeartbeats 800000 in
theorem six (a b c d e f : Kˣ) :
    ratio a b d + ratio d c f =
      ratio b c e + ratio a e f + ratio (a*c) (b*f) (d*e) := by
  simp only [ratio,div_eq_mul_inv,symbol_left,symbol_right,inverse_symbol,right_inv]
  rw [skew c b,skew c d,skew c e,skew c f,skew d e,skew b e,skew f e]
  nth_rw 1 [skew e e]
  abel

end
end ACSP.Milnor
