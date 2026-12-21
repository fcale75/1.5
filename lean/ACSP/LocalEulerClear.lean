import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # Clearing the dual Euler factor in the local functional equation -/
namespace ACSP.OddDivision
open Polynomial
noncomputable section
variable {k : Type} [Field k] {P Q Z : Polynomial k} {m s : ℕ}

theorem dual_eval (degree : Q.natDegree ≤ m) {z : k} (nz : z ≠ 0) :
    (reflect m Q).eval z = Q.eval z⁻¹ * z^m := by
  let := invertibleOfNonzero (inv_ne_zero nz)
  have e := eval₂_reflect_mul_pow (RingHom.id k) z⁻¹ m Q degree
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,inv_pow,← div_eq_mul_inv] at e
  exact (div_eq_iff (pow_ne_zero m nz)).mp e

/-- It suffices to have the pointwise equation for infinitely many twists.
Here m is the dimension of inertia invariants and s the Swan conductor. -/
theorem clear_euler (dim : m ≤ 2) (degree : Q.natDegree ≤ m) {b : k}
    (h : {z : k | z ≠ 0 ∧ Q.eval z⁻¹ * Z.eval z =
      z^(2-m+s) * P.eval z * b}.Infinite) :
    reflect m Q * Z = (P * C b) * X^(2+s) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply h.mono
  rintro z ⟨nz,e⟩
  change eval z _ = eval z _
  rw [eval_mul,dual_eval degree nz,eval_mul,eval_mul,eval_C,eval_pow,eval_X,
    mul_right_comm _ (z^m),e,show 2+s = (2-m+s)+m by omega,pow_add]
  ring

end
end ACSP.OddDivision
