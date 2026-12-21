import ACSP.CurvePullVariables

/-! # Only the term of highest weight can survive above infinity -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {p : ℕ}
namespace OddMap
variable (M : OddMap k p)

variable {M} {m : ℕ} {f : k → k → k}

theorem Pull.term (u : M.Pull m f False) (i : ℕ) (v : m + 2*i ≤ n) (c : k) :
    M.Pull n (fun x y => f x y * (c * x^i)) (m + 2*i < n ∨ c = 0) := by
  have e := u.mul ((M.pull_const (n-(m+2*i)) c).mul (M.pull_pow i))
  simpa only [show m+(n-(m+2*i)+2*i) = n by omega,false_or,or_false,
    show n-(m+2*i) ≠ 0 ↔ m+2*i < n by omega] using e

theorem Pull.partialSum (u : M.Pull m f False) (A : k[X]) {j : ℕ} (le : m + 2*j ≤ n) :
    M.Pull n (fun x y => ∑ i ∈ Finset.range j, f x y * (A.coeff i * x^i)) True := by
  induction j with
  | zero => simpa using M.pull_const n 0
  | succ j ih =>
    have lt : m+2*j < n := by omega
    have e := (ih (by omega)).add (u.term j lt.le (A.coeff j)) (Or.inl trivial)
    simp only [Finset.sum_range_succ]
    simpa only [lt,true_or,true_and] using e

theorem Pull.polynomial (u : M.Pull m f False) (A : k[X]) (v : A = 0 ∨ m + 2*A.natDegree ≤ n) :
    M.Pull n (fun x y => f x y * A.eval x) (A = 0 ∨ m + 2*A.natDegree < n) := by
  by_cases z : A = 0
  · simpa [z] using M.pull_const n 0
  have le := v.resolve_left z
  have e := (u.partialSum A le).add (u.term _ le A.leadingCoeff) (Or.inl trivial)
  have nz := leadingCoeff_ne_zero.mpr z
  simp only [true_and,nz,or_false] at e
  simp only [z,false_or,eval_eq_sum_range,Finset.sum_range_succ,mul_add,Finset.mul_sum]
  exact e

end OddMap

end
end ACSP.Inversion.HamiltonCurve.Pole
