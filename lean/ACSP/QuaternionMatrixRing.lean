import ACSP.QuaternionScalarPoints
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The quaternion splitting over any ring where 2, r and b are units -/
namespace ACSP.Hermitian.ScalarPoints
open Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section

abbrev Two (R : Type) := Matrix (Fin 2) (Fin 2) R

variable {P : Type} [CommRing P] {a b : P} (r : P)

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


variable (h u v : P)

def decodeQuaternion (M : Two P) : ℍ[P,a,b] :=
  ⟨h * (M 0 0 + M 1 1), h*u * (M 0 0 - M 1 1),
   h * (v*M 0 1 + M 1 0), h*u * (v*M 0 1 - M 1 0)⟩

variable (half : 2*h = 1) (ir : r*u = 1) (ib : b*v = 1)
include half ir ib

theorem recover_realization (x : ℍ[P,a,b]) :
    decodeQuaternion h u v (realization r x) = x := by
  ext <;> simp [decodeQuaternion,realization] <;> grind

theorem realization_recover (a : P) (M : Two P) :
    realization r (decodeQuaternion h u v M : ℍ[P,a,b]) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [decodeQuaternion,realization] <;> grind

def matrixEquiv (root : r^2 = a) (half : 2*h = 1) (ir : r*u = 1) (ib : b*v = 1) : ℍ[P,a,b] ≃ₐ[P] Two P where
  toFun := realization r
  invFun := decodeQuaternion h u v
  left_inv := recover_realization r h u v half ir ib
  right_inv := realization_recover r h u v half ir ib a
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
end ACSP.Hermitian.ScalarPoints
