import ACSP.DihedralBaseChange

/-! # The trace applied to all four coefficients -/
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

def transfer : E →+ D where
  toFun x := R.equiv.symm ⟨T (B.equiv x).re,T (B.equiv x).imI,
    T (B.equiv x).imJ,T (B.equiv x).imK⟩
  map_zero' := by apply R.equiv.injective; ext <;> simp
  map_add' x y := by apply R.equiv.injective; ext <;> simp

theorem transfer_coordinates (x : E) :
    R.equiv (transfer R B x) =
      ⟨T (B.equiv x).re,T (B.equiv x).imI,T (B.equiv x).imJ,T (B.equiv x).imK⟩ :=
  R.equiv.apply_symm_apply _

theorem transfer_conjugate (x : E) :
    transfer R B (star x) = star (transfer R B x) := by
  apply R.equiv.injective
  rw [R.conj,transfer_coordinates,transfer_coordinates,B.conj]
  ext <;> simp

theorem transfer_scalar (x : F) : transfer R B (e₀ x) = d₀ (T x) := by
  apply R.equiv.injective
  rw [transfer_coordinates,B.equiv.commutes,R.equiv.commutes]
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

theorem trace_scalar_left (q : ℚ) (x : F) : T (ι q * x) = q * T x := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

variable {R B} (M : BaseChange R B)
theorem transfer_mul (x : D) (y : E) :
    transfer R B (embed M x * y) = x * transfer R B y := by
  apply R.equiv.injective
  rw [transfer_coordinates,map_mul,map_mul,embed_coordinates,transfer_coordinates]
  ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,M.left,M.right,
    zero_mul,add_zero,map_add,map_sub,mul_assoc,trace_scalar_left]

end
end ACSP.Hermitian.Trace
