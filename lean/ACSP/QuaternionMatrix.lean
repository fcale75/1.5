import ACSP.SplitPairing
import Mathlib.Tactic.FieldSimp

/-!
# Splitting a quaternion algebra in coordinates adapted to a quadratic subfield

For i² = a = r² and j² = b, send i to diag(r,-r) and j to
the matrix with off-diagonal entries b and 1. Quaternion conjugation
then becomes the adjugate.
-/
namespace ACSP.SplitUnitary
open Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section

variable {P : Type*} [Field P] {a b : P} (r : P)

def realization (x : ℍ[P,a,b]) : Two P :=
  !![x.re + r*x.imI, b*(x.imJ + r*x.imK); x.imJ - r*x.imK, x.re - r*x.imI]

theorem realization_mul (root : r^2 = a) (x y : ℍ[P,a,b]) :
    realization r (x*y) = realization r x * realization r y := by
  subst a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realization,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem realization_star (x : ℍ[P,a,b]) :
    realization r (star x) = adjugate (realization r x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realization,adjugate_fin_two] <;> ring

variable [NeZero (2:P)]

def recover (M : Two P) : ℍ[P,a,b] :=
  ⟨(M 0 0 + M 1 1)/2,(M 0 0 - M 1 1)/(2*r),
    (M 0 1/b + M 1 0)/2,(M 0 1/b - M 1 0)/(2*r)⟩

theorem recover_realization (nr : r ≠ 0) (nb : b ≠ 0) (x : ℍ[P,a,b]) :
    recover r (realization r x) = x := by
  ext <;> simp [recover,realization] <;> field_simp <;> ring

theorem realization_recover (a : P) (nr : r ≠ 0) (nb : b ≠ 0) (M : Two P) :
    realization r (recover r M : ℍ[P,a,b]) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realization,recover] <;> field_simp <;> ring

def matrixEquiv (root : r^2 = a) (nr : r ≠ 0) (nb : b ≠ 0) : ℍ[P,a,b] ≃ₐ[P] Two P where
  toFun := realization r
  invFun := recover r
  left_inv := recover_realization r nr nb
  right_inv := realization_recover r a nr nb
  map_mul' := realization_mul r root
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realization] <;> ring
  commutes' c := by
    change realization r (↑c : ℍ[P,a,b]) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realization,Algebra.algebraMap_eq_smul_one]

end
end ACSP.SplitUnitary
