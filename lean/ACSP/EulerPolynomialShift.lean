import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import ACSP.IndexDilation

/-! # Fixed shifts of the Hilbert polynomial -/
namespace ACSP.Polarization.Euler
open Filter Polynomial Topology
noncomputable section
set_option maxHeartbeats 1100000

open Inversion.Index
variable {p q : ℝ[X]}

theorem beyond_roots (p : ℝ[X]) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n : ℝ) ≤ x → x ∉ p.roots := by
  obtain ⟨a,ha⟩ := p.roots.toFinset.finite_toSet.bddAbove
  obtain ⟨b,hb⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop b] with n hn x hx mem
  have e : x ≤ a := ha (Multiset.mem_toFinset.mpr mem)
  exact (not_lt_of_ge e) (hb.trans_le ((Nat.cast_le.mpr hn).trans hx))

theorem large_twist (nz : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) ≠ 0 ∧ positiveRoots (taylor (n : ℝ) p) = 0 := by
  filter_upwards [beyond_roots p] with n hn
  refine ⟨fun h => hn _ le_rfl ((mem_roots nz).mpr h),?_⟩
  unfold positiveRoots
  apply Multiset.card_eq_zero.mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨m,pos⟩ := Multiset.mem_filter.mp hx
  have z := (mem_roots ((taylor_eq_zero _ _).not.mpr nz)).mp m
  rw [IsRoot.def,taylor_eval] at z
  exact hn (x+n) (le_add_of_nonneg_left pos.le) ((mem_roots nz).mpr z)

theorem shift_ratio (nz : p ≠ 0) (m : ℕ) :
    Tendsto (fun n : ℕ => p.eval ((n+m : ℕ) : ℝ) / p.eval (n:ℝ)) atTop (𝓝 1) := by
  have h := (taylor (m : ℝ) p).div_tendsto_atTop_leadingCoeff_div_of_degree_eq p
    (degree_taylor _ _)
  rw [leadingCoeff_taylor,div_self (leadingCoeff_ne_zero.mpr nz)] at h
  simpa only [Function.comp_def,taylor_eval,Nat.cast_add] using
    h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem shift_bound (nz : p ≠ 0) (m : ℕ) {a b : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, a * (p.eval (n:ℝ))^2 ≤ b * (p.eval ((n+m : ℕ) : ℝ))^2) :
    a ≤ b := by
  have t := ((shift_ratio nz m).pow 2).const_mul b
  rw [one_pow,mul_one] at t
  apply ge_of_tendsto t
  filter_upwards [h,large_twist nz] with n hn hne
  change a ≤ b * (_ / _)^2
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_ne_zero hne.1)]
  exact hn

end
end ACSP.Polarization.Euler
