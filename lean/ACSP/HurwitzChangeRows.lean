import ACSP.HurwitzHamiltonPlane
import ACSP.HurwitzIntegralBasis

/-! # Left quaternionic coordinates for the integral isometry group

The column action of A in the anti-diagonal basis becomes right
multiplication by the conjugate transpose of P⁻¹ A P on rows.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Matrix Hermitian Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
local notation "H₀" => hamilton.hermitian signature
local notation "V₀" => Fin 3 → Q

theorem signature_gram :
    diagonalJ = diagonal (fun m => algebraMap ℚ Q (signature m).val) := by
  ext m n : 1
  fin_cases m <;> fin_cases n <;> simp [diagonalJ,signature,diagonal]

theorem signature_pair (x y : V₀) :
    (H₀).h x y = (x ᵥ* diagonalJ) ⬝ᵥ star y := by
  simp only [signature_gram,hermitian,dotProduct,vecMul_diagonal,Pi.star_apply]

theorem row_criterion (T : M) :
    (∀ x y : V₀, (H₀).h (x ᵥ* T) (y ᵥ* T) = (H₀).h x y) ↔ T * diagonalJ * Tᴴ = diagonalJ := by
  simp only [signature_pair,star_vecMul,dotProduct_mulVec,vecMul_vecMul]
  constructor
  · intro h
    ext m n : 1
    simpa using h (Pi.single m 1) (Pi.single n 1)
  intro h x y
  rw [h]

def asRows (A : M) : M := (inverseJ * A * basisJ)ᴴ
def asColumns (T : M) : M := basisJ * Tᴴ * inverseJ

theorem asRows_asColumns (T : M) : asRows (asColumns T) = T := by
  simp only [asRows,asColumns,Matrix.mul_assoc,inverseJ_basis,mul_one]
  rw [← Matrix.mul_assoc,inverseJ_basis,one_mul,conjTranspose_conjTranspose]

theorem asColumns_asRows (A : M) : asColumns (asRows A) = A := by
  simp only [asRows,asColumns,conjTranspose_conjTranspose,Matrix.mul_assoc,basisJ_inverse,mul_one]
  rw [← Matrix.mul_assoc,basisJ_inverse,one_mul]

theorem asRows_mul (A B : M) : asRows (A*B) = asRows B * asRows A := by
  unfold asRows
  rw [← conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc basisJ inverseJ,basisJ_inverse,one_mul]

theorem asRows_one : asRows 1 = 1 := by
  rw [asRows,mul_one,inverseJ_basis,conjTranspose_one]

end
end ACSP.Hurwitz.Arithmetic
