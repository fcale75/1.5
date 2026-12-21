import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The shear calculation in Proposition 4.6

Write m = n+1. The first term of the difference is independent of n.
The second term has a factor t^n. Pairing with D gives the difference
of the first two diagonal entries modulo the conductor.
-/
namespace ACSP.Shear
open Matrix
open scoped Matrix

variable {P : Type*} [Field P]

abbrev Mat (P : Type*) := Matrix (Fin 3) (Fin 3) P

def D (a b c : P) : Mat P := diagonal ![a,b,c]
def R (a b : P) : Mat P := diagonal ![a⁻¹,-b⁻¹,0]
def Z (t : P) (n : ℕ) (A : Mat P) := (2 * t^(n+2))⁻¹ • A
def g (t : P) (n : ℕ) (X : Mat P) : Mat P := 1 + t^(n+1) • X

theorem difference {t : P} (ht : t ≠ 0) (n : ℕ) (X A : Mat P) :
    g t n X * Z t n A * (g t n X)ᵀ - Z t n A =
      (2*t)⁻¹ • (X * A + A * Xᵀ) + (t^n / 2) • (X * A * Xᵀ) := by
  have h₁ : t^(n+1) * (2 * t^(n+2))⁻¹ = (2*t)⁻¹ := by
    rw [mul_inv_rev,mul_inv_rev,show n+2=n+1+1 by rfl,pow_succ t (n+1),mul_inv_rev]
    calc
      _ = (t^(n+1) * (t^(n+1))⁻¹) * (t⁻¹ * 2⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul]
  have h₂ : (2*t)⁻¹ * t^(n+1) = t^n / 2 := by
    rw [mul_inv_rev,pow_succ,div_eq_mul_inv]
    calc
      _ = (t⁻¹ * t) * (t^n * 2⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ht,one_mul]
  have h₃ := (mul_comm _ _).trans h₁
  have h₄ := (mul_comm _ _).trans h₂
  simp only [g,Z,transpose_add,transpose_one,transpose_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,h₁,h₃,h₄,smul_add]
  abel

theorem first_term {a b : P} (ha : a ≠ 0) (hb : b ≠ 0) (c : P) (X : Mat P) :
    trace (D a b c * (X * R a b + R a b * Xᵀ)) = 2 * (X 0 0 - X 1 1) := by
  simp [trace,Fin.sum_univ_three,D,R,diagonal_mul,mul_diagonal]
  field_simp
  ring

theorem pairing [NeZero (2 : P)] {a b t : P} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : t ≠ 0) (c : P) (n : ℕ) (X : Mat P) :
    trace (D a b c * (g t n X * Z t n (R a b) * (g t n X)ᵀ - Z t n (R a b))) =
      (X 0 0 - X 1 1)/t + t^n / 2 * trace (D a b c * (X * R a b * Xᵀ)) := by
  rw [difference ht,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,
    trace_smul,trace_smul,first_term ha hb]
  simp only [smul_eq_mul]
  congr 1
  field_simp

end ACSP.Shear
