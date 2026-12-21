import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Large prime divisors of polynomial values

For c = f(a) nonzero, the values f(a + c n! m)/c are integral and
congruent to one modulo n!. One of them differs from both signs of
one, so has a prime divisor larger than n.
-/
namespace ACSP.Auxiliary
open Polynomial

theorem avoid_two (f : ℤ[X]) (hd : 0 < f.natDegree) (a d : ℤ) (nd : d ≠ 0) :
    ∃ m : ℤ, f.eval (a + d*m) ≠ f.eval a ∧ f.eval (a + d*m) ≠ - f.eval a := by
  have finite (c : ℤ) : {x | f.eval x = c}.Finite := by
    have h : f - C c ≠ 0 := by
      intro eq
      rw [sub_eq_zero.mp eq,natDegree_C] at hd
      exact (lt_irrefl _ hd)
    simpa only [IsRoot,eval_sub,eval_C,sub_eq_zero] using finite_setOfPred_isRoot h
  have inj : Function.Injective (fun m : ℤ => a + d*m) := fun _ _ h =>
    mul_left_cancel₀ nd (add_left_cancel h)
  obtain ⟨_,⟨m,rfl⟩,h⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finite
    ((finite (f.eval a)).union (finite (-f.eval a)))
  exact ⟨m,fun e => h (Or.inl e),fun e => h (Or.inr e)⟩

theorem prime_divisor (f : ℤ[X]) (hd : 0 < f.natDegree) (n : ℕ) :
    ∃ t : ℕ, t.Prime ∧ n < t ∧ ∃ b : ℤ, (t : ℤ) ∣ f.eval b := by
  have nf : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨a,_,ha⟩ := (Set.infinite_univ (α := ℤ)).exists_notMem_finite (finite_setOfPred_isRoot nf)
  change f.eval a ≠ 0 at ha
  let N : ℤ := n.factorial
  have nn : N ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero n)
  obtain ⟨m,h₁,h₂⟩ := avoid_two f hd a _ (mul_ne_zero ha nn)
  let b := a + f.eval a * N * m
  obtain ⟨x,hx⟩ := sub_dvd_eval_sub b a f
  let r := 1 + N * m * x
  have eq : f.eval b = f.eval a * r := by
    rw [sub_eq_iff_eq_add.mp hx]
    unfold b r
    ring
  have nr : r.natAbs ≠ 1 := by
    intro e
    rcases (show r = 1 ∨ r = -1 by omega) with h|h
    · exact h₁ (by rw [h,mul_one] at eq; exact eq)
    · exact h₂ (by rw [h,mul_neg_one] at eq; exact eq)
  obtain ⟨t,ht,div⟩ := Nat.exists_prime_and_dvd nr
  have dv : (t:ℤ) ∣ r := Int.natCast_dvd.mpr div
  refine ⟨t,ht,?_,b,eq.symm ▸ dvd_mul_of_dvd_right dv _⟩
  by_contra! le
  have d : (t:ℤ) ∣ N := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial ht.pos le)
  have one : (t:ℤ) ∣ 1 := by
    have h := dvd_sub dv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d m) x)
    simpa only [r,add_sub_cancel_right] using h
  exact ht.ne_one (Nat.dvd_one.mp (by simpa using Int.natCast_dvd.mp one))

end ACSP.Auxiliary
