import ACSP.PrincipalTwist
import ACSP.PureFactor
import ACSP.LocalAnnulus

/-! # A commutator with a prescribed pure leading term

For small pure x choose y anticommuting with x. Multiplication by
powers of x arranges ‖x‖ < ‖y‖ ≤ 1. Use g = 1 + y for small y and
g = (1 + y)² otherwise. In either case solve g w - w g = x g with
w small. This makes the commutator of g and 1 + w equal to 1 + x
up to an error strictly smaller than x.
-/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

omit [IsUltrametricDist D] in
theorem scale_anti {x y : D} (nx : x ≠ 0) (small : ‖x‖ < 1)
    (ny : y ≠ 0) (anti : y*x = -(x*y)) :
    ∃ z : D, ‖x‖ < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ z*x = -(x*z) := by
  have high : 1 < ‖x‖⁻¹ := one_lt_inv₀ (norm_pos_iff.mpr nx) |>.mpr small
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow (inv_pos.mpr (norm_pos_iff.mpr ny)) high
  refine ⟨y * (x⁻¹)^n,?_,?_,?_⟩
  · rw [norm_mul,norm_zpow,norm_inv]
    rw [zpow_add_one₀ (zero_lt_one.trans high).ne',← div_eq_mul_inv,
      lt_div_iff₀ (norm_pos_iff.mpr nx),inv_mul_lt_iff₀ (norm_pos_iff.mpr ny)] at hi
    exact hi
  · rw [norm_mul,norm_zpow,norm_inv]
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ny)).mp (by rwa [mul_one])
  rw [mul_assoc,((Commute.refl x).inv_left₀.zpow_left₀ n).eq,← mul_assoc,anti,neg_mul,mul_assoc]

theorem two_unit {p : ℕ} (odd : Odd p) (small : ‖(p : D)‖ < 1) : ‖(2 : D)‖ = 1 := by
  obtain ⟨n,rfl⟩ := odd
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at small
  have e : ‖-((2 : D) * n)‖ = 1 := ClassSet.small_unit (by
    rw [← neg_add',norm_neg]
    exact small)
  rw [norm_neg,norm_mul] at e
  exact le_antisymm (by simpa using norm_natCast_le_one D 2)
    (e.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one D n)))

theorem anti_add_unit {x y : D} (two : ‖(2 : D)‖ = 1)
    (nx : x ≠ 0) (hy : ‖y‖ ≤ 1) (anti : y*x = -(x*y)) :
    ‖1+y‖ = 1 := by
  have eq : ‖1+y‖ = ‖1-y‖ := by
    have h : (1+y)*x = x*(1-y) := by rw [add_mul,one_mul,anti,mul_sub,mul_one,sub_eq_add_neg]
    have r := congrArg norm h
    rw [norm_mul,norm_mul,mul_comm ‖x‖] at r
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr nx) r
  have le := norm_add_le_max (1+y) (1-y)
  rw [show (1+y)+(1-y) = 2 by rw [← one_add_one_eq_two]; abel, two,← eq,max_self] at le
  exact le_antisymm ((norm_add_le_max _ _).trans (max_le norm_one.le hy)) le

theorem solve_small_bracket {x y : D} (two : ‖(2 : D)‖ = 1)
    (nx : x ≠ 0) (lt : ‖x‖ < ‖y‖) (hy : ‖y‖ ≤ 1) (anti : y*x = -(x*y)) :
    ∃ (g : Dˣ) (w : D), (g ∈ principalUnits D ∨ ∃ u : Dˣ, g = u^2) ∧
      ‖g.val‖ = 1 ∧ ‖w‖ < 1 ∧ g.val*w - w*g.val = x*g.val := by
  have ey := anti_add_unit two nx hy anti
  let u := Units.mk0 (1+y) (norm_ne_zero_iff.mp (ey.trans_ne one_ne_zero))
  have b : u.val*x - x*u.val = (2*y)*x := by
    change (1+y)*x - x*(1+y) = _
    rw [add_mul,one_mul,mul_add,mul_one,two_mul,add_mul,anti]
    abel
  have cy : Commute y u.val := (Commute.one_right y).add_right (Commute.refl y)
  have pair : ∃ (g : Dˣ) (a : D), (g ∈ principalUnits D ∨ ∃ t : Dˣ, g = t^2) ∧
      ‖g.val‖ = 1 ∧ ‖a‖ = ‖y‖ ∧ Commute g.val a ∧ g.val*x - x*g.val = a*x := by
    rcases hy.eq_or_lt with h|h
    · refine ⟨u^2,2*(2*y),Or.inr ⟨u,rfl⟩,?_,?_,?_,?_⟩
      · rw [Units.val_pow_eq_pow_val,norm_pow,show ‖u.val‖ = 1 from ey,one_pow]
      · rw [norm_mul,norm_mul,two,one_mul,one_mul]
      · rw [Units.val_pow_eq_pow_val,two_mul,two_mul]
        exact ((cy.symm.add_right cy.symm).add_right (cy.symm.add_right cy.symm)).pow_left _
      rw [sq,Units.val_mul]
      change (1+y)*(1+y)*x - x*((1+y)*(1+y)) = _
      have h₁ : y*(y*x) = x*(y*y) := by
        rw [anti,mul_neg,← mul_assoc,anti,neg_mul,neg_neg,mul_assoc]
      simp only [mul_add,add_mul,one_mul,mul_one,two_mul,mul_assoc]
      rw [h₁]
      simp only [anti]
      abel
    · refine ⟨u,2*y,Or.inl ?_,ey,by rw [norm_mul,two,one_mul],?_,b⟩
      · change ‖1+y-1‖ < 1
        rwa [add_sub_cancel_left]
      rw [two_mul]
      exact cy.symm.add_right cy.symm
  obtain ⟨g,a,good,unit,norm,comm,br⟩ := pair
  have pos : 0 < ‖a‖ := norm.symm ▸ (norm_nonneg _).trans_lt lt
  refine ⟨g,a⁻¹*x*g.val,good,unit,?_,?_⟩
  · rw [norm_mul,unit,mul_one,norm_mul,norm_inv,inv_mul_lt_iff₀ pos,mul_one,norm]
    exact lt
  rw [← mul_assoc,← mul_assoc,comm.inv_right₀.eq,mul_assoc a⁻¹ g.val x,
    ← sub_mul,
    mul_assoc a⁻¹ x g.val,← mul_sub,br,inv_mul_cancel_left₀ (norm_pos_iff.mp pos)]

end
end ACSP.OddDivision
