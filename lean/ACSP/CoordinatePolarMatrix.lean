import ACSP.TraceFactorColumns

/-! # Recovering the polarization of a coordinate from its pullback -/
namespace ACSP.Inversion.Index
open Matrix Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (e : J ≃ I) (N : ℕ)

omit [DecidableEq J] in
theorem pull_entry (M : Matrix I I Rational) (j l : J) :
    ((factorColumns e N)ᴴ * M * factorColumns e N) j l =
      (N*N) • M (e j) (e l) := by
  rw [column_restriction,mul_smul,nsmul_eq_mul,nsmul_eq_mul,
    (Nat.cast_commute N ((N : Rational) * M (e j) (e l))).eq]

theorem recover_coordinate (nz : N ≠ 0) (M : Matrix I I Rational) (i : J)
    (eq : (factorColumns e N)ᴴ * M * factorColumns e N =
      (N*N)^2 • single i i 1) :
    M = (N*N) • single (e i) (e i) 1 := by
  have : IsAddTorsionFree Rational := .of_module_rat _
  apply Matrix.ext
  intro u v
  obtain ⟨j,rfl⟩ := e.surjective u
  obtain ⟨l,rfl⟩ := e.surjective v
  have h := congrArg (fun T : Matrix J J Rational => T j l) eq
  simp only [pull_entry,Matrix.smul_apply, sq, mul_smul] at h
  rw [Matrix.smul_apply]
  apply nsmul_right_injective (Nat.mul_ne_zero nz nz)
  simpa only [mul_smul,single_apply,e.injective.eq_iff] using h

end
end ACSP.Inversion.Index
