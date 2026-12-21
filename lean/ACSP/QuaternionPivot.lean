import ACSP.DiagonalForm

/-!
# Choosing a unit for orthogonal elimination

Over a split quaternion algebra the two signs can both fail. In that
case t has trace zero and square one. The ratio of 2 - t to 2 + t
provides a third choice.
-/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section
variable {F A : Type} [Field F] [Ring A] [StarRing A] [Algebra F A] [CharZero A]
    (B : QuaternionModel F A)

include B in
omit [CharZero A] in
theorem unit_of_norm (x : A) (h : x * star x ≠ 0) : IsUnit x :=
  ((B.comm x).isUnit_mul_iff.mp (B.scalar x h)).1

include B in
theorem bad_signs (t : A) (minus : ¬ IsUnit (1-t)) (plus : ¬ IsUnit (1+t)) :
    star t = -t ∧ t*t = 1 := by
  have one := not_ne_iff.mp (mt (B.unit_of_norm (1-t)) minus)
  have two := not_ne_iff.mp (mt (B.unit_of_norm (1+t)) plus)
  rw [star_sub,star_one] at one
  rw [star_add,star_one] at two
  have nz : (2 : F) ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F A) h
    rw [map_ofNat,map_zero] at e
    exact two_ne_zero e
  have unit : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr nz).map (algebraMap F A)
  have h : 2 * (star t + t) = 0 := by
    calc
      _ = (1+t) * (1+star t) - (1-t) * (1-star t) := by noncomm_ring
      _ = 0 := by rw [one,two,sub_zero]
  have st := eq_neg_of_add_eq_zero_left (unit.mul_left_cancel (h.trans (mul_zero _).symm))
  refine ⟨st,?_⟩
  rw [st,sub_neg_eq_add] at one
  exact sub_eq_zero.mp (show t*t - 1 = 0 from calc
    _ = -((1-t)*(1+t)) := by noncomm_ring
    _ = 0 := by rw [one,neg_zero])

include B in
theorem third_choice (t : A) (st : star t = -t) (tt : t*t = 1) :
    ∃ r : A, r * star r = 1 ∧ IsUnit (1 - r) ∧ IsUnit (1 - t * star r) := by
  let s := 2+t
  have hs : star s = 2-t := by rw [show s = 2+t from rfl,star_add,star_ofNat,st,sub_eq_add_neg]
  have unit : IsUnit s := by
    apply B.unit_of_norm
    rw [hs,show s = 2+t from rfl,show (2+t)*(2-t) = 4-t*t by
      rw [add_mul,mul_sub,mul_sub,two_mul t,mul_two t]
      norm_num,tt]
    norm_num
  let u := unit.unit
  let r := star s * u.inv
  have eq : r*s = star s := by
    change star s * u.inv * u.val = _
    rw [mul_assoc,Units.inv_val,mul_one]
  have h : star s * star r = s := by rw [← star_mul,eq,star_star]
  have norm : r * star r = 1 := by
    apply (unit.star).mul_left_cancel
    rw [mul_one,← mul_assoc,(show star s * r = r * star s from by
      unfold r
      rw [mul_assoc]
      exact congrArg (star s * ·)
        (Commute.units_inv_left (u := u) (B.comm s)).symm.eq),mul_assoc,h,eq]
  refine ⟨r,norm,?_,?_⟩
  · apply unit.mul_right_iff.mp
    rw [sub_mul,one_mul,eq,hs,show s = 2+t from rfl,show 2+t-(2-t) = 2*t by noncomm_ring]
    apply B.unit_of_norm
    rw [star_mul,star_ofNat,st,← mul_assoc, mul_assoc (2:A) t, mul_neg,tt]
    norm_num
  apply unit.star.mul_left_iff.mp
  have com : star s * t = t * star s := by rw [hs]; noncomm_ring
  rw [mul_sub,mul_one,← mul_assoc,com,mul_assoc,h,hs,show s = 2+t from rfl,
    show 2-t-t*(2+t) = 2-3*t-t*t by noncomm_ring,tt,
    show 2-3*t-1 = 1-3*t by rw [show (2:A) = 1+1 by norm_num]; abel]
  apply B.unit_of_norm
  rw [star_sub,star_mul,star_one,star_ofNat,st,show (1-3*t)*(1- -t*3) = 1-9*(t*t)
    by noncomm_ring,tt]
  norm_num

include B in
theorem pivot (t : A) : IsUnit (1-t) ∨
    ∃ r : A, r * star r = 1 ∧ IsUnit (1 - r) ∧ IsUnit (1 - t * star r) := by
  by_cases m : IsUnit (1-t)
  · exact Or.inl m
  right
  by_cases p : IsUnit (1+t)
  · refine ⟨-1,by simp,?_,by simpa using p⟩
    rw [sub_neg_eq_add]
    apply B.unit_of_norm
    rw [one_add_one_eq_two,star_ofNat]
    norm_num
  obtain ⟨st,tt⟩ := B.bad_signs t m p
  exact B.third_choice t st tt

end
end ACSP.Hermitian.QuaternionModel
