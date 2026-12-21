import ACSP.SmallReverser
import ACSP.ReverserIdentity

/-! # A single commutator for every principal unit of norm one

The first factor is a principal unit times a square. Both factors
therefore preserve any line stable under principal units and squares. -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

variable [StarRing D] {K : Type} [Field K] [Algebra K D] (B : QuaternionModel K D)

theorem exact_principal_commutator {d : Dˣ} (one : B.normUnits d = 1)
    (hd : d ∈ principalUnits D) (two : ‖(2:D)‖ = 1) :
    ∃ s t u : Dˣ, s ∈ principalUnits D ∧ u ∈ principalUnits D ∧ d = ⁅s*t^2,u⁆ := by
  by_cases ne : d = 1
  · exact ⟨1,1,1,ne ▸ hd,ne ▸ hd,by simp [ne]⟩
  obtain ⟨y,lt,le,nt,rev⟩ := small_reverser B one ne hd two
  have nz : (2:D) ≠ 0 := norm_ne_zero_iff.mp (two.trans_ne one_ne_zero)
  have ny : 2*y ≠ 0 := mul_ne_zero nz (norm_pos_iff.mp ((norm_nonneg _).trans_lt lt))
  let a := (1+d.val)*(2:D)⁻¹
  have size : ‖a-1‖ = ‖d.val-1‖ := by
    have h : (a-1)*2 = d.val-1 := by
      unfold a
      rw [sub_mul,mul_assoc,inv_mul_cancel₀ nz,mul_one,one_mul,← one_add_one_eq_two]
      abel
    simpa only [norm_mul,two,mul_one] using congrArg norm h
  have ha : ‖a-1‖ < 1 := size.trans_lt hd
  let s := Units.mk0 a (norm_ne_zero_iff.mp ((ClassSet.small_unit ha).trans_ne one_ne_zero))
  let t := Units.mk0 (1+y) nt
  let g := s*t^2
  let w := (2*y)⁻¹ * ((a-1)*(1+y)^2)
  have sw : ‖w‖ < 1 := by
    have ht : ‖1+y‖ ≤ 1 := (norm_add_le_max _ _).trans (max_le norm_one.le le)
    unfold w
    rw [norm_mul,norm_inv,norm_mul,two,one_mul,norm_mul,size,norm_pow,
      inv_mul_lt_iff₀ ((norm_nonneg _).trans_lt lt),mul_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) ht)) lt
  have hu : ‖(1+w)-1‖ < 1 := by rwa [add_sub_cancel_left]
  let u := Units.mk0 (1+w) (norm_ne_zero_iff.mp ((ClassSet.small_unit hu).trans_ne one_ne_zero))
  have hg : g.val = a*(1+y)^2 := by rw [Units.val_mul,Units.val_pow_eq_pow_val]; rfl
  have eq : (2*y)*u.val = g.val-(1+y^2) := by
    change (2*y)*(1+w) = _
    rw [hg,mul_add,mul_one,show 2*y*w = (a-1)*(1+y)^2 from mul_inv_cancel_left₀ ny _,
      sub_mul,one_mul,sq (1+y),add_mul,one_mul,mul_add y,mul_one,sq y,two_mul]
    abel
  refine ⟨s,t,u,ha,hu,?_⟩
  have e : g*u = d*u*g := Units.ext (reverser_identity ny rev rfl hg eq)
  change d = ⁅g,u⁆
  rw [commutatorElement_def,e,mul_inv_cancel_right,mul_inv_cancel_right]

end
end ACSP.OddDivision
