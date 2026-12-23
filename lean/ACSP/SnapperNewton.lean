import ACSP.SnapperConsecutive
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
namespace ACSP.Polarization.Snapper
noncomputable section
variable (m : ℕ)

open Polynomial

theorem difference_subsequence (f : ℕ → ℤ) (n r : ℕ) :
    (fwdDiff m)^[r] f n = (fwdDiff 1)^[r] (fun j : ℕ => f (j*m+n)) 0 := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    apply congrArg (fun g : ℕ → ℤ => (fwdDiff (1:ℕ))^[r] g 0)
    funext j
    simp only [fwdDiff,add_mul,one_mul,add_right_comm (j*m) m n]

theorem choose_polynomial (i : ℕ) :
    ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = n.choose i := by
  refine ⟨descPochhammer ℝ i * C ((i.factorial:ℝ)⁻¹),fun n => ?_⟩
  have hi : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

theorem polynomial_of_difference (f : ℕ → ℤ) (r : ℕ) (h : (fwdDiff 1)^[r] f = 0) :
    ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (f n : ℝ) := by
  choose q hq using choose_polynomial
  let b (i : ℕ) := (fwdDiff 1)^[i] f 0
  have formula (n : ℕ) : f n = ∑ i ∈ Finset.range r, (n.choose i : ℤ) * b i := by
    have t := shift_eq_sum_fwdDiff_iter (1:ℕ) f n 0
    simp only [smul_eq_mul,mul_one,zero_add,nsmul_eq_mul] at t
    refine t.trans ?_
    apply Finset.sum_congr_of_eq_on_inter
    · intro i hi hr
      have le := le_of_not_gt (mt Finset.mem_range.mpr hr)
      simp [killed_later 1 h le]
    · intro i hi hn
      have lt : n < i := Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hn))
      simp [Nat.choose_eq_zero_of_lt lt]
    · intros; rfl
  refine ⟨∑ i ∈ Finset.range r, q i * C (b i : ℝ),fun n => ?_⟩
  rw [formula n]
  simp [eval_finsetSum,hq]

end
end ACSP.Polarization.Snapper
