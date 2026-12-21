import ACSP.HamiltonOrthogonalClass
import ACSP.CurveFirstFactor

/-! # Splitting the doubled class into the two pullbacks by complementary projectors -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Matrix
open scoped Quaternion Matrix
noncomputable section
variable {F I J : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {P : Type} [AddCommGroup P]
set_option maxHeartbeats 1200000

theorem SquareClass.projector_sum (C : SquareClass O P) (u : O)
    (b : Basis J ℚ F) (d : I → Fˣ) (i : I) (n : ℕ)
    (pol : C.polar C.L = n • polarization b d) (pr : u.val = factorProjection J i) :
    C.pull u (C.L+C.L) + C.pull (1-u) (C.L+C.L) = C.L+C.L := by
  apply C.orthogonal
  change u.valᴴ * C.polar C.L * u.val +
    (1-u.val)ᴴ * C.polar C.L * (1-u.val) = C.polar C.L
  rw [pr,pol]
  simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_add]
  exact congrArg (fun a => n • a) (projection_polarization b d i)

theorem SquareClass.identity_pull (C : SquareClass O P) :
    C.pull 1 (C.L+C.L) = C.L+C.L := by
  have h : C.scales 1 1 := by
    apply C.of_polar
    change (1 : Matrix (I × J) (I × J) Rational)ᴴ * C.polar C.L * 1 = (1 : ℕ)^2 • C.polar C.L
    rw [conjTranspose_one,one_mul,mul_one,one_pow,one_smul]
  exact h.trans (by change (1 : ℕ)^2 • _ = _; rw [one_pow,one_smul])

end
end ACSP.Arithmetic.HamiltonSplit
