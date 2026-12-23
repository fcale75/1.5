import ACSP.SimpleEulerRoot

/-! # The degree of a dilation from the simple zero at the origin

Write q(1+t) = t r(1+t). After cancelling t² the identity for the
squares of Euler characteristics can be evaluated at t = 0.
-/
namespace ACSP.CurveDegree
open Polynomial Inversion.Index
noncomputable section
set_option maxHeartbeats 1600000

theorem dilation_degree (q : ℝ[X]) (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 = 0)
    (bound : positiveRoots q ≤ 1) (n d : ℕ)
    (h : ∀ m : ℕ, q.eval ((n:ℝ)*m + 1) ^ 2 = (d:ℝ) * q.eval ((m:ℝ)+1)^2) :
    d = n^2 := by
  obtain ⟨r,hr,ne⟩ := simple_one q h0 h1 bound
  have eq : (C (n:ℝ) * r.comp (C (n:ℝ)*X + 1)) ^ 2 =
      C (d:ℝ) * r.comp (X + 1) ^ 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun m : ℕ => ((m+1:ℕ):ℝ)) := by
      intro a b e
      exact Nat.succ.inj (Nat.cast_injective (R := ℝ) e)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨m,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_pow,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one]
    have he := h (m+1)
    rw [hr] at he
    simp only [eval_mul,eval_sub,eval_X,eval_C,add_sub_cancel_right] at he
    apply mul_left_cancel₀ (show (((m+1:ℕ):ℝ))^2 ≠ 0 by positivity)
    convert! he using 1 <;> ring
  have e := congrArg (fun p : ℝ[X] => p.eval 0) eq
  simp only [eval_pow,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one,mul_zero,zero_add,
    mul_pow] at e
  have z := mul_right_cancel₀ (pow_ne_zero 2 ne) e
  exact_mod_cast z.symm

end
end ACSP.CurveDegree
