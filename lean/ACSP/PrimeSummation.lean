import ACSP.PrimeDivergence
import Mathlib.Algebra.BigOperators.Intervals

/-! # Partial summation for reciprocal prime norms -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)


def difference (k : ℕ) : ℝ := (k : ℝ)⁻¹ - ((k+1 : ℕ) : ℝ)⁻¹

theorem difference_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ difference k := by
  have h : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) h).mpr (Nat.cast_le.mpr (Nat.le_succ k)))

theorem difference_sum {m n : ℕ} (pos : 1 ≤ m) (le : m ≤ n) :
    (m : ℝ)⁻¹ = (n : ℝ)⁻¹ + ∑ k ∈ Finset.Ico 1 n, if m ≤ k then difference k else 0 := by
  rw [← Finset.sum_filter,Finset.Ico_filter_le,max_eq_right pos]
  have h := Finset.sum_Ico_sub (fun k : ℕ => (k : ℝ)⁻¹) le
  simp only [Finset.sum_sub_distrib] at h
  simp only [difference,Finset.sum_sub_distrib]
  linarith

def upto (T : Finset Pl) (k : ℕ) : ℝ :=
  ((T.filter fun v => v.asIdeal.absNorm ≤ k).card : ℝ)

theorem sum_by_counts {T : Finset Pl} {n : ℕ} (le : ∀ v ∈ T, v.asIdeal.absNorm ≤ n) :
    ∑ v ∈ T, weight v.asIdeal =
      upto T n * (n : ℝ)⁻¹ + ∑ k ∈ Finset.Ico 1 n, upto T k * difference k := by
  have eq : upto T n = (T.card : ℝ) := by unfold upto; rw [Finset.filter_eq_self.mpr le]
  have h (v : Pl) (hv : v ∈ T) := difference_sum
    (Nat.pos_of_ne_zero (mt (Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).mp v.ne_bot)) (le v hv)
  unfold weight
  rw [Finset.sum_congr rfl h,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,eq,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem weighted_count {T U : Finset Pl} {n : ℕ} {c : ℝ}
    (le : ∀ v ∈ T, v.asIdeal.absNorm ≤ n) (le' : ∀ v ∈ U, v.asIdeal.absNorm ≤ n)
    (h : ∀ k ≤ n, c * upto T k ≤ upto U k) :
    c * ∑ v ∈ T, weight v.asIdeal ≤ ∑ v ∈ U, weight v.asIdeal := by
  rw [sum_by_counts le,sum_by_counts le',mul_add,← mul_assoc,Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (h n le_rfl) (by positivity))
    (Finset.sum_le_sum (fun k hk => ?_))
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h k hi.le) (difference_nonneg lo)

end
end ACSP.Counting
