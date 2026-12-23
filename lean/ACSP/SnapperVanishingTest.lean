import Mathlib.Algebra.Polynomial.Roots
import ACSP.SnapperNewton

/-! # The d-th difference of a homogeneous Euler polynomial detects its coefficient -/
namespace ACSP.Polarization.Snapper
open Polynomial
noncomputable section

theorem difference_int_cast (f : ℤ → ℤ) (d : ℕ) (n : ℕ) :
    (fwdDiff (1:ℕ))^[d] (fun m : ℕ => f (m:ℤ)) n =
    (fwdDiff (1:ℤ))^[d] f (n:ℤ) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (fwdDiff (1:ℤ))]
    simp only [fwdDiff,ih,Nat.cast_add,Nat.cast_one]

theorem difference_detects (d : ℕ) (c : ℤ)
    (h : (fwdDiff (1:ℕ))^[d] (fun n : ℕ => c * (n:ℤ)^d) = 0) : c = 0 := by
  have e := difference_int_cast (fun z : ℤ => c * z^d) d 0
  rw [h,Pi.zero_apply] at e
  have f : (fun z : ℤ => c * z^d) = c • (fun z : ℤ => z^d) := rfl
  rw [f,fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial,Pi.smul_apply,smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (by simpa using Nat.factorial_ne_zero d)

theorem agree_large {p q : Polynomial ℝ} (m : ℕ)
    (h : ∀ n : ℕ, m ≤ n → p.eval (n:ℝ) = q.eval (n:ℝ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Function.Injective (fun n : ℕ => ((m+n:ℕ):ℝ)) :=
    fun _ _ e => Nat.add_left_cancel (Nat.cast_injective e)
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨n,rfl⟩
  exact h _ (Nat.le_add_right _ _)

theorem square_homogeneous {p : Polynomial ℝ} (d : ℕ) (c : ℝ)
    (one : p.eval 1 = c)
    (h : ∀ n : ℕ, 0 < n → p.eval (n:ℝ)^2 = (c * (n:ℝ)^d)^2) :
    p = C c * X^d := by
  have sq : p^2 = (C c * X^d)^2 := by
    apply agree_large 1
    intro n pos
    rw [eval_pow,eval_pow,eval_mul,eval_C,eval_pow,eval_X]
    exact h n pos
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact e
  · rw [e,eval_neg,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at one
    have z : c = 0 := by linarith
    simp [e,z]

end
end ACSP.Polarization.Snapper
