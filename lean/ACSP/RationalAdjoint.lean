import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational operators commuting with their adjoints

We use positivity over the rationals before extending scalars. If T commutes
with its adjoint then so does every polynomial in T. Such a polynomial cannot
have square zero unless it vanishes, which makes the minimal polynomial squarefree.
-/
namespace ACSP.ClassSet.Weighted
open Module Polynomial
noncomputable section
variable {I : Type*} [Fintype I] {w : I → ℚ} {A B D E : End ℚ (I → ℚ)}

def pair (w x y : I → ℚ) := ∑ i, w i * (x i * y i)

def Adj (w : I → ℚ) (A B : End ℚ (I → ℚ)) : Prop :=
  ∀ x y, pair w (A x) y = pair w x (B y)

theorem definite (hw : ∀ i, 0 < w i) (x : I → ℚ) (h : pair w x x = 0) : x = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i).le (mul_self_nonneg (x i)))).mp h
  funext i
  simpa [(hw i).ne'] using hz i (Finset.mem_univ i)

theorem Adj.add (h : Adj w A B) (k : Adj w D E) : Adj w (A+D) (B+E) := by
  intro x y
  simp only [LinearMap.add_apply, pair, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (h x y) (k x y)

theorem Adj.mul (h : Adj w A B) (k : Adj w D E) : Adj w (A*D) (E*B) := by
  intro x y
  rw [End.mul_apply, h, k, End.mul_apply]

theorem Adj.pow (h : Adj w A B) (n : ℕ) : Adj w (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ, pow_succ' B]; exact ih.mul h

theorem scalar_adj (w : I → ℚ) (a : ℚ) :
    Adj w (algebraMap ℚ (End ℚ (I → ℚ)) a) (algebraMap ℚ (End ℚ (I → ℚ)) a) := by
  intro x y
  change pair w (a • x) y = pair w x (a • y)
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm a]

theorem Adj.poly (h : Adj w A B) (p : ℚ[X]) : Adj w (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.commutes a (B^n)]
    exact (scalar_adj w a).mul (h.pow n)

omit [Fintype I] in
theorem poly_commute (h : Commute A B) (p : ℚ[X]) : Commute (aeval A p) B := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a =>
    rw [aeval_monomial]
    exact Commute.mul_left (Algebra.commutes a B) (h.pow_left n)

theorem Adj.square_zero (h : Adj w A B) (hw : ∀ i, 0 < w i) (hc : Commute A B)
    (hs : A * A = 0) : A = 0 := by
  have kill (v : I → ℚ) (hv : A v = 0) : B v = 0 := by
    apply definite hw
    rw [← h, ← End.mul_apply, hc.eq, End.mul_apply, hv, map_zero]
    simp [pair]
  apply LinearMap.ext
  intro x
  apply definite hw
  rw [h, kill (A x) (by rw [← End.mul_apply, hs]; rfl)]
  simp [pair]

theorem Adj.squarefree (h : Adj w A B) (hw : ∀ i, 0 < w i) (hc : Commute A B) :
    Squarefree (minpoly ℚ A) := by
  rintro p ⟨q, hq⟩
  let s := p * q
  have hm : minpoly ℚ A = p * s := hq.trans (mul_assoc _ _ _)
  have hn : s ≠ 0 := by
    intro e
    apply minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) A)
    rw [hm, e, mul_zero]
  have hz : aeval A s * aeval A s = 0 := by
    have eq : s * s = minpoly ℚ A * q := by rw [hm]; dsimp [s]; ac_rfl
    rw [← map_mul, eq, map_mul, minpoly.aeval, zero_mul]
  have c := (poly_commute (poly_commute hc s).symm s).symm
  have hd := minpoly.dvd ℚ A ((h.poly s).square_zero hw c hz)
  apply isUnit_of_dvd_one
  apply (mul_dvd_mul_iff_right hn).mp
  rwa [one_mul, ← hm]

end
end ACSP.ClassSet.Weighted
