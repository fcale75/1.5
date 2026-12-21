import ACSP.HamiltonSquareClass

/-! # The square root and homomorphism of the fourth power of the Poincaré pullback -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Matrix
open scoped Quaternion Matrix
noncomputable section
variable {F I J : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {P H : Type} [AddCommGroup P] [AddCommGroup H]
    {matrix : H →+ Matrix (I × J) (I × J) Rational}
local notation "Mat" => Matrix (I × J) (I × J) Rational


/-- The map from line bundles to homomorphisms and the pullback of
the Poincaré bundle under the graph of a homomorphism. -/
structure Picard (O : Subring (Mat)) (P : Type) [AddCommGroup P] (matrix : H →+ Mat) where
  faithful : Function.Injective matrix
  inv : P →+ P
  hom : P →+ H
  negate : ∀ x, hom x = 0 → inv x = -x
  pull : O → P →+ P
  comm : ∀ u x, inv (pull u x) = pull u (inv x)
  adjoint : ∀ u x, matrix (hom (pull u x)) = u.valᴴ * matrix (hom x) * u.val
  poincare : H → P
  fixed : ∀ f, inv (poincare f) = poincare f
  associated : ∀ f, matrix (hom (poincare f)) = matrix f + (matrix f)ᴴ

namespace Picard
variable (C : Picard O P matrix) (f : H)

/-- The symmetric square root of the fourth tensor power. -/
def square : SquareClass O P where
  L := C.poincare f + C.poincare f
  inv := C.inv
  symmetric := by rw [map_add,C.fixed]
  polar := matrix.comp C.hom
  negate x h := C.negate x (C.faithful (h.trans (map_zero _).symm))
  pull := C.pull
  comm := C.comm
  adjoint := C.adjoint

def bundle := (C.square f).L + (C.square f).L

theorem fourth : C.bundle f = (4 : ℕ) • C.poincare f := by
  change (C.poincare f + C.poincare f) + (C.poincare f + C.poincare f) = _
  rw [show (4 : ℕ) = 2 * 2 from rfl,mul_smul,two_smul,two_smul]

variable (b : Basis J ℚ F) (d : I → Fˣ)

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem self_adjoint : (polarization b d)ᴴ = polarization b d := by
  apply Matrix.ext
  intro p q
  have eq : value b d q p = value b d p q := by
    by_cases he : p.1 = q.1
    · simp only [value,he,ite_true]
      ring
    simp [value,he,Ne.symm he]
  simp only [conjTranspose_apply,polarization,of_apply,eq]
  simp

variable (e : ℕ) (mat : matrix f = (2^e : ℕ) • polarization b d)
include mat

theorem twice : C.hom (C.poincare f) = (2 : ℕ) • f := by
  apply C.faithful
  rw [C.associated,two_smul,map_add,mat,conjTranspose_nsmul,self_adjoint]

theorem polar : (C.square f).polar (C.square f).L = (2^(e+2) : ℕ) • polarization b d := by
  change matrix (C.hom (C.poincare f + C.poincare f)) = _
  rw [map_add,C.twice f b d e mat,← two_smul ℕ,map_nsmul,map_nsmul,mat,
    pow_succ',pow_succ',mul_smul,mul_smul]

theorem eight : C.hom (C.bundle f) = (8 : ℕ) • f := by
  rw [C.fourth,map_nsmul,C.twice f b d e mat,← mul_smul]
  rfl

end Picard
end
end ACSP.Arithmetic.HamiltonSplit
