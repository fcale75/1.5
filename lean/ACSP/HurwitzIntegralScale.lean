import ACSP.HurwitzRationalScale

/-! # Integral conjugates of matrices congruent to one modulo p -/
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

theorem integral_entry {x y : Q} (e : x * B.b = B.b * y)
    (h : Multiple (order : Set Q) p x) : y ∈ order := by
  obtain ⟨a,ha,rfl⟩ := h
  have t := congrArg (fun q : Q => star B.b * q) e
  change star B.b * (p • a * B.b) = star B.b * (B.b * y) at t
  rw [← mul_assoc (star B.b) B.b,B.rev,← nsmul_eq_mul,smul_mul_assoc,mul_smul_comm,
    ← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ] at t
  have eq := smul_right_injective Q (Nat.cast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) t
  rw [← eq]
  exact order.mul_mem (conjugate_integral B.mem) (order.mul_mem ha B.mem)

theorem integral_change {g : Linear} (h : Congruent p g) :
    Integral (rowMatrix (B.rational (toPlane g))) := by
  intro m n
  have e : (1 : M) m n * B.b = B.b * (1 : M) m n := by
    rw [Matrix.one_apply]
    split <;> simp
  have r := B.relation (toPlane g) m n
  have t := (rows_congruent p g).mp h m n
  rw [Matrix.sub_apply] at t
  have u := B.integral_entry (y := rowMatrix (B.rational (toPlane g)) m n - (1 : M) m n)
    (by rw [sub_mul,mul_sub,r,e]) t
  simpa using order.add_mem u (integral_one m n)

end PrimeScalar

end
end ACSP.Hurwitz.Arithmetic
