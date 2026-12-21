import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic with roots of different absolute values

The small root of X² - X + a is the fixed point of x ↦ x² + a
on the ball of radius |a|. No restriction on the residue characteristic
is necessary.
-/
namespace ACSP.OddDivision
open Metric
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

theorem small_quadratic {a : K} (small : ‖a‖ < 1) : ∃ x : K, x * (1-x) = a := by
  let B := {x : K | ‖x‖ ≤ ‖a‖}
  let f := fun x : K => x^2 + a
  have cl : IsClosed B := isClosed_le continuous_norm continuous_const
  have m : Set.MapsTo f B B := by
    intro x hx
    change ‖x‖ ≤ ‖a‖ at hx
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le _ le_rfl
    rw [norm_pow,sq]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx.trans small.le)).trans hx
  have c : ContractingWith ‖a‖₊ (m.restrict f B B) := by
    refine ⟨NNReal.coe_lt_one.mp small,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x) (f y) ≤ ‖a‖ * dist (x:K) (y:K)
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le x.property y.property)) (norm_nonneg _)
  obtain ⟨x,_,fixed,_⟩ := ContractingWith.exists_fixedPoint' cl.isComplete m c
    (show (0 : K) ∈ B by change ‖(0:K)‖ ≤ ‖a‖; simp) (edist_ne_top _ _)
  change x^2 + a = x at fixed
  exact ⟨x,by rw [mul_sub,mul_one,← sq,sub_eq_iff_eq_add',fixed]⟩

theorem large_trace {t n : K} (h : ‖n‖ < ‖t‖ ^ 2) : ∃ z : K, z * (t-z) = n := by
  have nt : t ≠ 0 := by
    intro z
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact (norm_nonneg _).not_gt h
  have small : ‖n / t^2‖ < 1 := by
    rw [norm_div,norm_pow]
    exact (div_lt_one (pow_pos (norm_pos_iff.mpr nt) 2)).mpr h
  obtain ⟨x,hx⟩ := small_quadratic small
  refine ⟨t*x,?_⟩
  calc
    _ = t^2 * (x * (1-x)) := by ring
    _ = n := by rw [hx,mul_div_cancel₀ _ (pow_ne_zero _ nt)]

end ACSP.OddDivision
