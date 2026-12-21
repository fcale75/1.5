import ACSP.DilationSection
import ACSP.Levi

/-! # Dilation on the full Siegel unipotent subgroup -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

def symmetricSpace (I K : Type) [Field K] : Submodule K (Matrix I I K) where
  carrier := {B | B.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun h k => Matrix.IsSymm.add h k
  smul_mem' := fun c _ h => Matrix.IsSymm.smul h c

local notation "S" => symmetricSpace I K

def upperShear (B : S) : GroupSp I K := upper B.val B.property
def lowerShear (B : S) : GroupSp I K := lower B.val B.property

theorem upperShear_add (B C : S) : upperShear (B+C) = upperShear B * upperShear C :=
  upper_add _ _ _ _

def leviAction (A : GL I K) : S →ₗ[K] S where
  toFun B := ⟨A.val * B.val * A.valᵀ,conjugate_param A B.val B.property⟩
  map_add' B C := Subtype.ext (by
    change A.val * (B.val+C.val) * A.valᵀ = _
    rw [Matrix.mul_add,Matrix.add_mul]
    rfl)
  map_smul' c B := Subtype.ext (by
    change A.val * (c • B.val) * A.valᵀ = _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl)

theorem levi_upperShear (A : GL I K) (B : S) :
    levi A * upperShear B * (levi A)⁻¹ = upperShear (leviAction A B) :=
  mul_inv_eq_iff_eq_mul.mpr (levi_shear A B.val B.property)

variable [CharZero K]

def twiceMatrix (I K : Type) [Fintype I] [DecidableEq I] [Field K] [CharZero K] : GL I K :=
  Units.map (algebraMap K (Matrix I I K)).toMonoidHom (Units.mk0 2 (by norm_num))

theorem twice_matrix : (twiceMatrix I K).val = (2:K) • (1 : Matrix I I K) :=
  Algebra.algebraMap_eq_smul_one _

theorem twice_central (A : GL I K) : Commute A (twiceMatrix I K) := by
  apply Units.ext
  change A.val * (twiceMatrix I K).val = (twiceMatrix I K).val * A.val
  rw [twice_matrix,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem fourfold (B : S) : leviAction (twiceMatrix I K) B = (4:ℕ) • B := by
  apply Subtype.ext
  change (twiceMatrix I K).val * B.val * (twiceMatrix I K).valᵀ = (4:ℕ) • B.val
  rw [twice_matrix,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,← Nat.cast_smul_eq_nsmul K]
  norm_num

theorem upperShear_dilation : Dilation (upperShear (I := I) (K := K)) (levi (twiceMatrix I K)) := by
  refine ⟨upperShear_add,fun B => ?_⟩
  rw [levi_upperShear,fourfold,show (4:ℕ) = 1+1+1+1 from rfl,add_smul,add_smul,add_smul,
    one_smul,upperShear_add,upperShear_add,upperShear_add]
  simp [pow_succ]

end
end ACSP.Sp

