import ACSP.DivisionOrder
import Mathlib.RingTheory.LittleWedderburn

/-! # The residue division ring is a finite field -/
namespace ACSP.OddDivision
open Filter Topology
noncomputable section
variable {A : Type} [NormedDivisionRing A] [IsUltrametricDist A]

def smallIdeal (A : Type) [NormedDivisionRing A] [IsUltrametricDist A] : Ideal (order A) where
  carrier := {x | ‖x.val‖ < 1}
  zero_mem' := norm_zero.trans_lt zero_lt_one
  add_mem' x y := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x y)
  smul_mem' a b h := by
    change ‖a.val * b.val‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.property).trans_lt h

instance smallIdeal_twoSided : (smallIdeal A).IsTwoSided := by
  constructor
  intro x y hx
  change ‖x.val * y.val‖ < 1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) y.property).trans_lt hx

theorem residue_field (A : Type) [NormedDivisionRing A] [IsUltrametricDist A] [ProperSpace A] :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (π : order A →+* k),
      ∀ x : order A, π x = 0 ↔ ‖x.val‖ < 1 := by
  let J := smallIdeal A
  let π := Ideal.Quotient.mk J
  have ker (x : order A) : π x = 0 ↔ ‖x.val‖ < 1 := Ideal.Quotient.eq_zero_iff_mem
  have : CompactSpace (order A) := by
    apply isCompact_iff_compactSpace.mp
    have eq : (order A : Set A) = Metric.closedBall 0 1 := Set.ext fun x => by
      rw [Metric.mem_closedBall,dist_zero_right]
      rfl
    rw [eq]
    exact isCompact_closedBall _ _
  have lc : IsLocallyConstant π := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    apply Ideal.Quotient.eq.mpr
    change ‖y.val - x.val‖ < 1
    rw [← dist_eq_norm]
    exact hy
  have fin : Finite (order A ⧸ J) := by
    have h := lc.range_finite
    rw [Set.range_eq_univ.mpr Ideal.Quotient.mk_surjective] at h
    exact Set.finite_univ_iff.mp h
  have : Nontrivial (order A ⧸ J) := by
    refine ⟨π 1,0,?_⟩
    rw [ne_eq,ker,Subring.coe_one,norm_one]
    exact lt_irrefl _
  have : NoZeroDivisors (order A ⧸ J) := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change π a * π b = 0 → π a = 0 ∨ π b = 0
    rw [← map_mul,ker,ker,ker,Subring.coe_mul,norm_mul]
    exact fun h => or_iff_not_imp_left.mpr fun ha =>
      lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (le_of_not_gt ha)) h
  have := NoZeroDivisors.to_isDomain (order A ⧸ J)
  exact ⟨_,(Finite.isDomain_to_isField (order A ⧸ J)).toField,fin,π,ker⟩

end
end ACSP.OddDivision

