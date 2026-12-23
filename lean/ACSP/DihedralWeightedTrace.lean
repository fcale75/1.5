import ACSP.DihedralTracedForm

/-! # The four weighted squares in the norm of a scalar extension -/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
variable {R B} (M : BaseChange R B)
variable [IsTotallyReal F] {σ : F →+* ℝ} {a : F}
    (away : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ a) (neg : Algebra.trace ℚ F a < 0)

include away neg in
theorem weighted_square {x : F} (orth : T (a*x) = 0) :
    0 ≤ T (a*x^2) ∧ (T (a*x^2) = 0 → x = 0) := by
  by_cases h : x = 0
  · simp [h]
  have p := square_positive away neg orth h
  exact ⟨p.le,fun e => (p.ne' e).elim⟩

include M in
omit [IsTotallyReal F] in
theorem norm_expansion (a : F) (q : E) :
    T (a * B.nrd q) = T (a*(B.equiv q).re^2) +
      (-R.a)*T (a*(B.equiv q).imI^2) + (-R.b)*T (a*(B.equiv q).imJ^2) +
      (-R.a)*(-R.b)*T (a*(B.equiv q).imK^2) := by
  have scal (u : ℚ) (x : F) : T (a * (ι u * x)) = u * T (a*x) := by
    rw [mul_left_comm,trace_scalar_left]
  have ra : -B.a = ι (-R.a) := by rw [M.left,map_neg]
  have rb : -B.b = ι (-R.b) := by rw [M.right,map_neg]
  rw [B.nrd_formula,ra,rb,← map_mul]
  simp only [mul_add,map_add,scal]

omit [IsTotallyReal F] in
theorem trace_coordinates_zero {a : F} {q : E} (h : transfer R B (e₀ a * q) = 0) :
    T (a * (B.equiv q).re) = 0 ∧ T (a * (B.equiv q).imI) = 0 ∧
    T (a * (B.equiv q).imJ) = 0 ∧ T (a * (B.equiv q).imK) = 0 := by
  have e := congrArg R.equiv h
  rw [transfer_coordinates,map_zero,← Algebra.smul_def,map_smul] at e
  exact ⟨congrArg QuaternionAlgebra.re e,congrArg QuaternionAlgebra.imI e,
    congrArg QuaternionAlgebra.imJ e,congrArg QuaternionAlgebra.imK e⟩

end
end ACSP.Hermitian.Trace
