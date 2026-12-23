import ACSP.HurwitzChangeRows

/-! # Both integrality and the isometry equation in row coordinates -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Matrix Hermitian Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
local notation "H₀" => hamilton.hermitian signature
local notation "V₀" => Fin 3 → Q

theorem Integral.starMatrix {A : M} (h : Integral A) : Integral Aᴴ :=
  fun m n => conjugate_integral (h n m)

theorem asRows_integral (A : M) : Integral (asRows A) ↔ Integral A := by
  constructor
  · intro h
    have a : Integral (asColumns (asRows A)) :=
      (basisJ_integral.mul h.starMatrix).mul inverseJ_integral
    rwa [asColumns_asRows] at a
  exact fun h => ((inverseJ_integral.mul h).mul basisJ_integral).starMatrix

theorem asRows_isometry (A : M) :
    asRows A * diagonalJ * (asRows A)ᴴ = diagonalJ ↔ Aᴴ * J * A = J := by
  have rel : (asRows A)ᴴ = inverseJ * A * basisJ := conjTranspose_conjTranspose _
  have e : basisJ * (asRows A)ᴴ = A * basisJ := by
    rw [rel,← Matrix.mul_assoc,← Matrix.mul_assoc,basisJ_inverse,one_mul]
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul] at f
  have key : asRows A * diagonalJ * (asRows A)ᴴ = basisJᴴ * (Aᴴ * J * A) * basisJ := by
    rw [← basisJ_form,← Matrix.mul_assoc,← Matrix.mul_assoc,f]
    simp only [Matrix.mul_assoc,e]
  rw [key,← basisJ_form]
  constructor
  · intro h
    have a := congrArg (fun X => inverseJᴴ * X * inverseJ) h
    have b : inverseJᴴ * basisJᴴ = 1 := by rw [← conjTranspose_mul,basisJ_inverse,conjTranspose_one]
    simp only [← Matrix.mul_assoc,b,one_mul] at a
    rwa [Matrix.mul_assoc _ basisJ inverseJ,Matrix.mul_assoc J basisJ inverseJ,
      basisJ_inverse,mul_one,mul_one] at a
  intro h
  rw [h]

theorem row_action_iff (A : M) :
    (∀ x y : V₀, (H₀).h (x ᵥ* asRows A) (y ᵥ* asRows A) = (H₀).h x y) ↔
      Aᴴ * J * A = J :=
  (row_criterion _).trans (asRows_isometry A)

end
end ACSP.Hurwitz.Arithmetic
