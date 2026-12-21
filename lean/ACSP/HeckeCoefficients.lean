import ACSP.DivisionOrder
import ACSP.WildOrder

/-!
# The integral ring of the coefficient field

The valuation need not be discrete. This allows the residue field to be
the algebraic closure of the field of two elements. Every nonzero
denominator divides a sufficiently large power of 2.
-/
namespace ACSP.Hecke
open OddDivision Filter Topology
noncomputable section
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem fraction (K : Type) [NormedField K] [IsUltrametricDist K] :
    IsFractionRing (order K) K := by
  apply IsFractionRing.of_field
  intro z
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨⟨z,h⟩,1,by rw [map_one,div_one]; rfl⟩
  have mem : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  exact ⟨1,⟨z⁻¹,mem⟩,by rw [map_one,one_div]; exact (inv_inv z).symm⟩

theorem divisible {d x : order K} (nd : d ≠ 0) : d ∣ x ↔ ‖x.val‖ ≤ ‖d.val‖ := by
  have nz : d.val ≠ 0 := mt ((order K).coe_eq_zero_iff).mp nd
  constructor
  · rintro ⟨a,rfl⟩
    rw [Subring.coe_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) a.property
  · intro h
    have mem : ‖x.val / d.val‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr nz)).mpr h
    exact ⟨⟨_,mem⟩,Subtype.ext (mul_div_cancel₀ _ nz).symm⟩

theorem open_multiples {d : order K} (nd : d ≠ 0) : IsOpen {x : order K | d ∣ x} := by
  have nz : d.val ≠ 0 := mt ((order K).coe_eq_zero_iff).mp nd
  have eq : {x : order K | d ∣ x} = Subtype.val ⁻¹' Metric.closedBall (0:K) ‖d.val‖ := by
    ext x
    simp [divisible nd,Metric.mem_closedBall]
  rw [eq]
  exact (IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.mpr nz)).preimage
    continuous_subtype_val

variable (decay : ‖(2:K)‖ < 1)
include decay

theorem small_power {x : order K} (ne : x ≠ 0) : ∃ n : ℕ, ‖(2:K)‖^n < ‖x.val‖ := by
  have nz : x.val ≠ 0 := mt ((order K).coe_eq_zero_iff).mp ne
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) decay).eventually
    (gt_mem_nhds (norm_pos_iff.mpr nz))).exists

theorem denominator {d : order K} (nd : d ≠ 0) : ∃ n : ℕ, d ∣ (2:order K)^n := by
  obtain ⟨n,hn⟩ := small_power decay nd
  refine ⟨n,(divisible nd).mpr ?_⟩
  rw [Subring.coe_pow,← one_add_one_eq_two (R := order K), Subring.coe_add,Subring.coe_one,one_add_one_eq_two,norm_pow]
  exact hn.le

theorem separated [CharZero K] (x : order K) (h : ∀ n : ℕ, (2:order K)^n ∣ x) : x = 0 := by
  by_contra ne
  obtain ⟨n,hn⟩ := small_power decay ne
  have le := (divisible (pow_ne_zero n (two_ne_zero : (2:order K) ≠ 0))).mp (h n)
  rw [Subring.coe_pow,← one_add_one_eq_two (R := order K), Subring.coe_add,Subring.coe_one,one_add_one_eq_two,norm_pow] at le
  exact hn.not_ge le

end
end ACSP.Hecke
