import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Odd order and reduction of traces in dimension two

In Lemma 4.8 wild inertia at the odd place has finite odd order on a
2-adic lattice. A short Cayley-Hamilton calculation gives scalar action
on the original lattice, without any statement about semisimplicity of
the residual representation on inertia.
-/
namespace ACSP.Inertia
open Matrix

variable {R k : Type*} [CommRing R] [Field k]

private lemma ch (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma advance (A : Matrix (Fin 2) (Fin 2) R) (a b : R) (n : ℕ)
    (e : A ^ n = a • A + b • (1 : Matrix (Fin 2) (Fin 2) R)) :
    A ^ (n+1) = (a * A.trace + b) • A +
      (-(a * A.det)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [pow_succ, e, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ch,
    smul_sub, smul_smul, smul_smul, add_smul, neg_smul]
  abel

private lemma odd_coeff (σ : R →+* k) (A : Matrix (Fin 2) (Fin 2) R)
    (trace0 : σ A.trace = 0) (unit : σ A.det ≠ 0) (n : ℕ) :
    ∃ a b : R, σ a ≠ 0 ∧
      A^(2*n+1) = a • A + b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,h,e⟩ := ih
    have eq := advance A _ _ _ (advance A _ _ _ e)
    rw [Nat.mul_succ, show 2*n+2+1 = 2*n+1+1+1 by omega]
    refine ⟨_,_,?_,eq⟩
    simp [trace0,h,unit]

/-- An odd power which is scalar forces a matrix of residual trace zero
and invertible reduction to be scalar, already over the coefficient ring. -/
theorem scalar_of_odd_power [IsDomain R] (σ : R →+* k)
    (A : Matrix (Fin 2) (Fin 2) R) (trace0 : σ A.trace = 0) (unit : σ A.det ≠ 0)
    (power : ∃ m : ℕ, Odd m ∧ ∃ c : R, A^m = c • (1 : Matrix (Fin 2) (Fin 2) R)) :
    ∃ d : R, A = d • (1 : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨_,⟨n,rfl⟩,c,hc⟩ := power
  obtain ⟨a,b,ha,e⟩ := odd_coeff σ A trace0 unit n
  have nz : a ≠ 0 := by intro eq; exact ha (by rw [eq,map_zero])
  have rel : a • A = (c-b) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [sub_smul, eq_sub_iff_add_eq]
    exact e.symm.trans hc
  have diag := congrArg (fun M => M 0 0) rel
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at diag
  refine ⟨A 0 0,?_⟩
  ext i j
  apply mul_left_cancel₀ nz
  have atij := congrArg (fun M => M i j) rel
  simp only [Matrix.smul_apply, smul_eq_mul] at atij ⊢
  rw [atij, ← mul_assoc, diag]

/-- Form used on wild inertia at a place of odd residue characteristic. -/
theorem scalar_of_odd_order [IsDomain R] (σ : R →+* k)
    (A : GL (Fin 2) R) (trace0 : σ A.val.trace = 0)
    (finiteOdd : ∃ m : ℕ, Odd m ∧ A^m = 1) :
    ∃ d : R, A.val = d • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have det := (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit
  apply scalar_of_odd_power σ A.val trace0 (det.map σ).ne_zero
  obtain ⟨m, odd, h⟩ := finiteOdd
  refine ⟨m,odd,1,?_⟩
  rw [← Units.val_pow_eq_pow_val, h, one_smul]
  rfl

end ACSP.Inertia
