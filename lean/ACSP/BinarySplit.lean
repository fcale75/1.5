import ACSP.QuaternionMatrix

/-!
# A splitting from u² - a v² = b

Let i act by multiplication on the quadratic algebra with basis 1,i.
Let j act by conjugation followed by multiplication by u + vi.
Only 2, a and b occur in the denominators of the inverse.
-/
namespace ACSP.Arithmetic.BinarySplit
open Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section
variable {P : Type} [Field P] {a b : P} (u v : P)
local notation "Q" => ℍ[P,a,b]
local notation "M" => Matrix (Fin 2) (Fin 2) P

def matrix (x : Q) : M :=
  !![x.re + u*x.imJ + a*v*x.imK, a*(x.imI - v*x.imJ - u*x.imK);
     x.imI + v*x.imJ + u*x.imK, x.re - u*x.imJ - a*v*x.imK]

theorem product (eq : u^2 - a*v^2 = b) (x y : Q) :
    matrix u v (x*y) = matrix u v x * matrix u v y := by
  subst b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem determinant (eq : u^2 - a*v^2 = b) (x : Q) :
    (matrix u v x).det = (x * star x).re := by
  subst b
  simp [det_fin_two,matrix]
  ring

def recover (m : M) : Q :=
  ⟨(m 0 0 + m 1 1)/2, (m 0 1 + a*m 1 0)/(2*a),
    (u*(m 0 0 - m 1 1) - v*(a*m 1 0 - m 0 1))/(2*b),
    (u*(a*m 1 0 - m 0 1) - a*v*(m 0 0 - m 1 1))/(2*a*b)⟩

variable [NeZero (2:P)] (eq : u^2 - a*v^2 = b) (na : a ≠ 0) (nb : b ≠ 0)

include eq na nb in
theorem left (x : Q) : recover u v (matrix u v x) = x := by
  subst b
  ext <;> simp [recover,matrix] <;> field_simp <;> ring

include eq na nb in
theorem right (m : M) : matrix u v (recover u v m : Q) = m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,recover] <;> field_simp <;> rw [← eq] <;> ring

def equiv (eq : u^2 - a*v^2 = b) (na : a ≠ 0) (nb : b ≠ 0) : Q ≃ₐ[P] M where
  toFun := matrix u v
  invFun := recover u v
  left_inv := left u v eq na nb
  right_inv := right u v eq na nb
  map_mul' := product u v eq
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring
  commutes' c := by
    change matrix u v (↑c : Q) = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix,Algebra.algebraMap_eq_smul_one]

end
end ACSP.Arithmetic.BinarySplit
