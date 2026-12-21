import ACSP.DoublingAction
import ACSP.DiagonalForm
import Mathlib.Tactic.Module

/-!
# The two parts of a Hermitian matrix in a doubled algebra

Write the doubled product as (a,b)(c,e) = (ac+λ e* b, ea+b c*).
For h = diag(1,1,d) the second coordinates W satisfy hW = -(hW)ᵗ.
Use the three independent entries to write W as a column u.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : F}

def gram (d : F) : Mat D := diagonal ![1,1,algebraMap F D d]

def skew (d : F) (u : Col D) : Mat D :=
  !![0, d • star (u 2), -(d • star (u 1));
    -(d • star (u 2)), 0, d • star (u 0);
    star (u 1), -star (u 0), 0]

def correction (W : Mat D) : Mat D := Matrix.of fun i j => ∑ k, star (W k j) * W i k

def mixed (A W : Mat D) : Mat D :=
  Matrix.of fun i j => ∑ k, (W k j * A i k + W i k * star (A k j))

include B in
theorem star_scale (a : F) (x : D) : star (a • x) = a • star x := by
  rw [Algebra.smul_def,star_mul,B.star_scalar,Algebra.smul_def,Algebra.commutes]

theorem real_scalar {x : D} (h : star x = x) [CharZero F] :
    algebraMap F D (real B x) = x := by
  apply B.equiv.injective
  rw [B.equiv.commutes]
  have r : star (B.equiv x) = B.equiv x := by rw [← B.conj,h]
  exact (QuaternionAlgebra.star_eq_self.mp r).symm

theorem trace_scalar [CharZero F] {A : Mat D} (fix : ∀ i, star (A i i) = A i i) (y : D) :
    tr B A • y = (A 0 0 + A 1 1 + A 2 2) * y := by
  rw [Algebra.smul_def,tr,Fin.sum_univ_three,map_add,map_add,
    real_scalar B (fix _),real_scalar B (fix _),real_scalar B (fix _)]

omit [StarRing D] in
theorem gram_mul (d : F) (A : Mat D) (i j : Fin 3) :
    (gram (D := D) d * A) i j = ![(1:F),1,d] i • A i j := by
  fin_cases i <;> simp [gram,diagonal_mul,Algebra.smul_def]

omit [StarRing D] in
theorem mul_gram (d : F) (A : Mat D) (i j : Fin 3) :
    (A * gram (D := D) d) i j = ![(1:F),1,d] j • A i j := by
  fin_cases j <;> simp [gram,mul_diagonal,Algebra.smul_def,Algebra.commutes]

theorem diagonal_fixed (nd : d ≠ 0) {A : Mat D} (h : Aᴴ * gram (D := D) d = gram (D := D) d * A)
    (i : Fin 3) : star (A i i) = A i i := by
  have hi := congrFun (congrFun h i) i
  rw [mul_gram,gram_mul,conjTranspose_apply] at hi
  have nz : ![(1:F),1,d] i ≠ 0 := by fin_cases i <;> simp [nd]
  simpa only [inv_smul_smul₀ nz] using congrArg
    (fun z : D => (![(1:F),1,d] i)⁻¹ • z) hi

end
end ACSP.Cayley.Double
