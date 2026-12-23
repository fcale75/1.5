import ACSP.DihedralNegativeTrace

/-! # The rational quaternion subalgebra in a scalar extension -/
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

structure BaseChange : Prop where
  left : B.a = ι R.a
  right : B.b = ι R.b

variable {R B} (M : BaseChange R B)

include M in
def embed : D →+* E where
  toFun x := B.equiv.symm ⟨ι (R.equiv x).re,ι (R.equiv x).imI,
    ι (R.equiv x).imJ,ι (R.equiv x).imK⟩
  map_zero' := by apply B.equiv.injective; ext <;> simp
  map_one' := by apply B.equiv.injective; ext <;> simp
  map_add' x y := by apply B.equiv.injective; ext <;> simp
  map_mul' x y := by
    apply B.equiv.injective
    rw [map_mul B.equiv,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply,map_mul]
    ext <;> simp [M.left,M.right]

theorem embed_coordinates (x : D) :
    B.equiv (embed M x) = ⟨ι (R.equiv x).re,ι (R.equiv x).imI,
      ι (R.equiv x).imJ,ι (R.equiv x).imK⟩ :=
  B.equiv.apply_symm_apply _

theorem embed_conjugate (x : D) : embed M (star x) = star (embed M x) := by
  apply B.equiv.injective
  rw [B.conj,embed_coordinates,embed_coordinates,R.conj]
  ext <;> simp

end
end ACSP.Hermitian.Trace
