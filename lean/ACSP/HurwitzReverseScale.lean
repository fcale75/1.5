import ACSP.HurwitzIntegralScale

/-! # Reversing the similarity uses the conjugate quaternion -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel
open Hermitian Hermitian.QuaternionModel
open scoped Matrix
local notation "G₀" => Form.group (hamilton.hermitian signature)
local notation "V₀" => Fin 3 → Q

namespace PrimeScalar
variable {p : ℕ} [Fact p.Prime] (B : PrimeScalar p)

theorem flip {x y : Q} (e : x * B.b = B.b * y) :
    y * star B.b = star B.b * x := by
  have t := congrArg (fun q : Q => star B.b * q * star B.b) e
  change star B.b * (x * B.b) * star B.b = star B.b * (B.b * y) * star B.b at t
  rw [← mul_assoc (star B.b) x,mul_assoc _ B.b,B.norm,← mul_assoc (star B.b) B.b,
    B.rev,(Nat.cast_comm p (star B.b * x)).symm, mul_assoc (p : Q),
    ← nsmul_eq_mul,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at t
  exact smul_right_injective Q (Nat.cast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) t.symm

theorem reverse (g : G₀) : B.conjugate.rational g = B.rational.symm g := by
  apply rowMatrix_injective
  apply Matrix.ext
  intro m n
  have u := B.relation (B.rational.symm g)
  rw [MulEquiv.apply_symm_apply] at u
  have h := (B.conjugate.relation g m n).symm.trans (B.flip (u m n))
  exact B.conjugate.unit.mul_right_inj.mp h

end PrimeScalar

end
end ACSP.Hurwitz.Arithmetic
