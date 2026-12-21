import ACSP.SimilitudeLevels
import ACSP.DivisionBall
import ACSP.InertiaResidue

/-! # A torsion-free neighbourhood in the algebraic closure -/
namespace ACSP.Picard.Sim
open Matrix Shear ClassSet LocalInertia IsUltrametricDist
open scoped Matrix
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {t : ℕ} [Fact t.Prime] {I : Type}
local notation "Ω" => AlgebraicClosure ℚ_[t]
local notation "ι" => algebraMap ℚ_[t] (AlgebraicClosure ℚ_[t])
local notation "O" => PadicInt.subring t
local notation "r" => ‖(t:ℚ_[t])‖

variable (t) in
theorem padic_radius_pos : 0 < r :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : t.Prime).ne_zero)

variable (t) in
def neatUnits : OpenSubgroup (Ω)ˣ :=
  unitBall (Ω) ((r)^2) (pow_pos (padic_radius_pos t) _)
    (pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by decide))

theorem neat_power {x : (AlgebraicClosure ℚ_[t])ˣ} (hx : x ∈ neatUnits t)
    {n : ℕ} (hn : r ≤ ‖(n:ℚ_[t])‖) (e : x^n = 1) : x = 1 := by
  by_contra ne
  have nz : x.val - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ne (Units.ext h))
  have s : ∑ i ∈ Finset.range n, x.val^i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right nz
    rw [geom_sum_mul,← Units.val_pow_eq_pow_val,e,Units.val_one,sub_self]
  have near : ‖∑ i ∈ Finset.range n, (x.val^i-1)‖ ≤ (r)^2 := by
    apply norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _)
    intro i _
    rw [← Units.val_pow_eq_pow_val]
    exact (neatUnits t).pow_mem hx i
  rw [Finset.sum_sub_distrib,s,zero_sub,norm_neg,Finset.sum_const,Finset.card_range,nsmul_one,
    ← map_natCast ι,norm_base] at near
  exact (mul_lt_of_lt_one_right (padic_radius_pos t) Padic.norm_p_lt_one).not_ge
    ((hn.trans near).trans_eq (pow_two _))

theorem neat_units_torsion {x : (AlgebraicClosure ℚ_[t])ˣ} (hx : x ∈ neatUnits t)
    {n : ℕ} (hn : 0 < n) (e : x^n = 1) : x = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : t ∣ n
    · obtain ⟨m,rfl⟩ := h
      rw [Nat.mul_comm,pow_mul] at e
      have hm := Nat.pos_of_mul_pos_left hn
      have lt : m < t*m := by
        simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : t.Prime).one_lt hm
      exact ih m lt hm (neat_power ((neatUnits t).pow_mem hx m) le_rfl e)
    apply neat_power hx _ e
    rw [Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : t.Prime).coprime_iff_not_dvd.mpr h)]
    exact Padic.norm_p_lt_one.le

end
end ACSP.Picard.Sim

