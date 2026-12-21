import ACSP.SmallAntiPair

/-! # Approximating principal units of reduced norm one by commutators -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

theorem bracket_step {x z : D} (small : ‖x‖ < 1) (nz : z ≠ 0)
    (norm : ‖x‖ = ‖z‖) (near : ‖z-x‖ < ‖z‖)
    (two : ‖(2:D)‖ = 1) (anti : ∃ y : D, y ≠ 0 ∧ y*x = -(x*y)) :
    ∃ g u : Dˣ, (g ∈ principalUnits D ∨ ∃ a : Dˣ, g = a^2) ∧ u ∈ principalUnits D ∧
      ‖(1+z) - (⁅g,u⁆ : Dˣ).val‖ < ‖z‖ := by
  have nx := norm_ne_zero_iff.mp (norm.trans_ne (norm_ne_zero_iff.mpr nz))
  obtain ⟨y,ny,hy⟩ := anti
  obtain ⟨y,lt,le,eq⟩ := scale_anti nx small ny hy
  obtain ⟨g,w,good,_,hw,br⟩ := solve_small_bracket two nx lt le eq
  have sm : ‖(1+w)-1‖ < 1 := by rwa [add_sub_cancel_left]
  have one := ClassSet.small_unit sm
  let u := Units.mk0 (1+w) (norm_ne_zero_iff.mp (one.trans_ne one_ne_zero))
  refine ⟨g,u,good,sm,?_⟩
  have h : (1+z - (⁅g,u⁆ : Dˣ).val)*u.val = (z-x)+z*w := by
    rw [sub_mul,← Units.val_mul,commutatorElement_def,inv_mul_cancel_right,
      Units.val_mul,Units.val_mul]
    have e : g.val*u.val = (1+w+x)*g.val := by
      change g.val*(1+w) = _
      rw [mul_add,mul_one,add_mul,add_mul,one_mul,← br]
      abel
    rw [e,mul_assoc,Units.mul_inv,mul_one]
    change (1+z)*(1+w)-(1+w+x) = _
    rw [add_mul,one_mul,mul_add,mul_one]
    abel
  have hz : ‖z*w‖ < ‖z‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr nz) hw
  have le := (norm_add_le_max _ _).trans_lt (max_lt near hz)
  rwa [← h,norm_mul,show ‖u.val‖ = 1 from one,mul_one] at le

variable [StarRing D] {K : Type} [Field K] [Algebra K D] (B : QuaternionModel K D)

include B in
omit [IsUltrametricDist D] in
theorem anti_pure {x : D} (hx : star x = -x) : ∃ y : D, y ≠ 0 ∧ y*x = -(x*y) := by
  obtain ⟨y,ny,sy,eq⟩ := Isotropic.pureFactor B x
  rw [star_mul,hx,sy,neg_mul_neg] at eq
  exact ⟨y,ny,by rw [eq,neg_neg]⟩

theorem pure_leading {d : Dˣ} (two : ‖(2:D)‖ = 1) (ne : d ≠ 1)
    (small : d ∈ principalUnits D) (one : d.val * star d.val = 1) :
    ∃ x : D, star x = -x ∧ ‖x‖ = ‖d.val-1‖ ∧ ‖d.val-1-x‖ < ‖d.val-1‖ := by
  let x := (2:D)⁻¹ * (d.val - star d.val)
  have pos : 0 < ‖d.val-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ne (Units.ext e))
  have inv : star d.val = (d⁻¹).val := by
    apply mul_left_cancel₀ d.ne_zero
    exact one.trans d.mul_inv.symm
  have ds : ‖star d.val - 1‖ = ‖d.val - 1‖ := by
    rw [inv,show (d⁻¹).val - 1 = -((d⁻¹).val * (d.val-1)) by
      rw [mul_sub,Units.inv_mul,mul_one,neg_sub],norm_neg,norm_mul,Units.val_inv_eq_inv_val,
      norm_inv,ClassSet.small_unit small,inv_one,one_mul]
  have near : ‖d.val-1-x‖ < ‖d.val-1‖ := by
    have eq : (2:D)*(d.val-1-x) = -((d.val-1)*(star d.val-1)) := by
      rw [mul_sub,show 2*x = d.val - star d.val from
        mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (two.trans_ne one_ne_zero)) _,
        two_mul,sub_mul,mul_sub,one,mul_one,one_mul]
      abel
    have e := congrArg norm eq
    rw [norm_mul,two,one_mul,norm_neg,norm_mul,ds] at e
    exact e.trans_lt (mul_lt_of_lt_one_right pos small)
  refine ⟨x,?_,?_,near⟩
  · unfold x
    rw [star_mul,star_sub,star_star,star_inv₀,star_ofNat,← neg_sub d.val,neg_mul,
      ((Commute.ofNat_left _ _).inv_left₀).eq]
  rw [sub_eq_add_neg] at near
  have e := norm_eq_of_add_norm_lt_max
    (near.trans_le (le_max_left ‖d.val-1‖ ‖-x‖))
  rwa [norm_neg,eq_comm] at e

include B in
theorem principal_bracket {d : Dˣ} (two : ‖(2:D)‖ = 1) (ne : d ≠ 1)
    (small : d ∈ principalUnits D) (one : d.val * star d.val = 1) :
    ∃ g u : Dˣ, (g ∈ principalUnits D ∨ ∃ a : Dˣ, g = a^2) ∧ u ∈ principalUnits D ∧
      ‖d.val - (⁅g,u⁆ : Dˣ).val‖ < ‖d.val-1‖ := by
  obtain ⟨x,pure,norm,near⟩ := pure_leading two ne small one
  have nz : d.val-1 ≠ 0 := sub_ne_zero.mpr fun e => ne (Units.ext e)
  simpa only [show 1 + (d.val - 1) = d.val by abel] using
    bracket_step (norm.trans_lt small) nz norm near two (anti_pure B pure)

end
end ACSP.OddDivision
