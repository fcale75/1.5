import ACSP.HurwitzScalarRelation

/-! # Scalar conjugation preserves the cubic condition whenever both matrices are integral -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel
open Hermitian Hermitian.QuaternionModel
open scoped Matrix
local notation "G₀" => Form.group (hamilton.hermitian signature)
local notation "V₀" => Fin 3 → Q

namespace PrimeScalar
variable {p : ℕ} (B : PrimeScalar p) (odd : Odd p)
    {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
    {g t : Linear}

include odd in
theorem same_residue (h : Linked B.b (mat g) (mat t)) :
    matrixAtTwo z root g = matrixAtTwo z root t := by
  let f := residueOrder z root
  let a : order := ⟨B.b,B.mem⟩
  apply Matrix.ext
  intro m n
  have e : integralPart g m n * a = a * integralPart t m n := Subtype.ext (h m n)
  have v := congrArg f e
  rw [map_mul,map_mul,mul_comm (f a)] at v
  exact mul_right_cancel₀ (B.residue_ne f odd) v

include odd in
theorem same_kernel (cover : HoroballCover)
    (h : Linked B.b (rowMatrix (toPlane g)) (rowMatrix (toPlane t))) :
    cubic (liftWords cover g) = 1 ↔ cubic (liftWords cover t) = 1 := by
  have e := B.conjugate.same_residue odd _ (third_root omegaThree) h.integral
  rw [← determinant_kernel _ (third_root omegaThree),← determinant_kernel _ (third_root omegaThree),
    recover_linear,recover_linear,delta_linear,delta_linear,e]

end PrimeScalar

end
end ACSP.Hurwitz.Arithmetic
