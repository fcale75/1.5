import ACSP.HurwitzScalarNorm

/-! # Transport an entrywise relation through the integral change of basis -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel
open Hermitian Hermitian.QuaternionModel
open scoped Matrix
local notation "G₀" => Form.group (hamilton.hermitian signature)
local notation "V₀" => Fin 3 → Q

def Linked (b : Q) (x y : M) : Prop := ∀ m n, x m n * b = b * y m n

namespace Linked
variable {b : Q} {x y u v : M}

theorem prod (h : Linked b x y) (t : Linked b u v) : Linked b (x*u) (y*v) := by
  intro m n
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_assoc,t,← mul_assoc,h,mul_assoc]

theorem adjoint (h : Linked b x y) : Linked (star b) yᴴ xᴴ := by
  intro m n
  simpa only [conjTranspose_apply,star_mul] using congrArg star (h n m).symm

theorem basis (b : Q) : Linked b basisJ basisJ := by
  intro m n
  fin_cases m <;> fin_cases n <;> simp [basisJ]

theorem inverse (b : Q) : Linked b inverseJ inverseJ := by
  intro m n
  fin_cases m <;> fin_cases n <;> simp [inverseJ]

theorem columns (h : Linked b x y) : Linked (star b) (asColumns y) (asColumns x) :=
  ((basis _).prod h.adjoint).prod (inverse _)

theorem integral {g t : Linear}
    (h : Linked b (rowMatrix (toPlane g)) (rowMatrix (toPlane t))) :
    Linked (star b) (mat t) (mat g) := by
  simpa only [toPlane_rows,asColumns_asRows] using h.columns

end Linked

end
end ACSP.Hurwitz.Arithmetic
