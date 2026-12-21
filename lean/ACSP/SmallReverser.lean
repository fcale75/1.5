import ACSP.PrincipalImage

/-! # Reversing a norm-one quaternion by an element of controlled size -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

variable [StarRing D] {K : Type} [Field K] [Algebra K D] (B : QuaternionModel K D)

omit [IsUltrametricDist D] in
theorem small_reverser {d : Dˣ} (one : B.normUnits d = 1)
    (ne : d ≠ 1) (hd : d ∈ principalUnits D) (two : ‖(2:D)‖ = 1) :
    ∃ y : D, ‖d.val-1‖ < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ 1+y ≠ 0 ∧ y*d.val = (d⁻¹).val*y := by
  obtain ⟨b,hb⟩ := reverse_norm_one B one
  have pos : 0 < ‖d.val-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ne (Units.ext e))
  have high : 1 < ‖d.val-1‖⁻¹ := (one_lt_inv₀ pos).mpr hd
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow (inv_pos.mpr (norm_pos_iff.mpr b.ne_zero)) high
  let z := b.val * ((d.val-1)⁻¹)^n
  have lt : ‖d.val-1‖ < ‖z‖ := by
    unfold z
    rw [norm_mul,norm_zpow,norm_inv]
    rw [zpow_add_one₀ (zero_lt_one.trans high).ne',← div_eq_mul_inv,
      lt_div_iff₀ pos,inv_mul_lt_iff₀ (norm_pos_iff.mpr b.ne_zero)] at hi
    exact hi
  have le : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_mul,norm_zpow,norm_inv]
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr b.ne_zero)).mp (by simpa using lo)
  have comm : Commute (d.val-1) d.val := (Commute.refl _).sub_left (Commute.one_left _)
  have eq : z*d.val = (d⁻¹).val*z := by
    unfold z
    rw [mul_assoc,(comm.inv_left₀.zpow_left₀ _).eq,← mul_assoc,
      ← Units.val_mul,hb,Units.val_mul,mul_assoc]
  by_cases h : 1+z = 0
  · refine ⟨-z,by rwa [norm_neg],by rwa [norm_neg],?_,by rw [neg_mul,mul_neg,eq]⟩
    rw [show z = -1 from eq_neg_of_add_eq_zero_right h,neg_neg,one_add_one_eq_two]
    exact norm_ne_zero_iff.mp (two.trans_ne one_ne_zero)
  exact ⟨z,lt,le,h,eq⟩

end
end ACSP.OddDivision
