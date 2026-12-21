import ACSP.CurvePullArithmetic

/-! # Pulling back constants and the two coordinates -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {p : ℕ}
namespace OddMap
variable (M : OddMap k p)

theorem pull_x : M.Pull 2 (fun x _ => x) False := by
  refine ⟨M.U,M.order_U.le,?_,?_,?_⟩
  · simp [lower,M.U_ne,M.order_U]
  · intro x y h e
    exact iff_false_intro (M.killed h e).2.1
  · intro x y z t h g e
    exact (M.finite_value h g e).2.1

theorem pull_y : M.Pull 3 (fun _ y => y) False := by
  refine ⟨M.V,M.order_V.le,?_,?_,?_⟩
  · simp [lower,M.V_ne,M.order_V]
  · intro x y h e
    exact iff_false_intro (M.killed h e).2.2
  · intro x y z t h g e
    exact (M.finite_value h g e).2.2

theorem pull_const (n : ℕ) (c : k) : M.Pull n (fun _ _ => c) (n ≠ 0 ∨ c = 0) := by
  have le : order (M.D^n * scalar k c) ≤ n * order M.D := by
    apply (order_prod _ _).trans
    rw [order_pow,order_scalar,add_zero]
  have eq : n*p^2 = n*order M.D + n := by
    rw [← M.order_D,mul_add,mul_one]
  refine ⟨M.D^n * scalar k c,by omega,?_,?_,?_⟩
  · by_cases z : n = 0
    · simp [z,lower,map_eq_zero_iff (scalar k) (scalar k).injective]
    exact iff_of_true (Or.inr (by omega)) (Or.inl z)
  · intro x y h e
    have val : value h M.D = M.s.eval x := subst_incl ..
    rw [map_mul,map_pow,val,(M.killed h e).1,value_scalar]
    by_cases z : n = 0
    · simp [z]
    simp [z]
  · intro x y z t h g e
    have val : value h M.D = M.s.eval x := subst_incl ..
    rw [map_mul,map_pow,val,value_scalar]

theorem pull_pow (i : ℕ) : M.Pull (2*i) (fun x _ => x^i) False := by
  induction i with
  | zero => simpa using M.pull_const 0 1
  | succ i ih =>
    simp only [Nat.mul_succ,pow_succ]
    simpa using ih.mul M.pull_x

end OddMap

end
end ACSP.Inversion.HamiltonCurve.Pole
