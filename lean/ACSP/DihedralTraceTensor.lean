import ACSP.DihedralTraceConstruction
import ACSP.QuaternionLocalTensor
import ACSP.RightHermitianForm

/-! # The trace in tensor coordinates, and passage to the opposite algebra -/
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
open scoped TensorProduct

theorem tensor_base (fix : ScalarFixed F E) (f : E ≃ₐ[F] F ⊗[ℚ] D) :
    ∃ (C : QuaternionModel F E) (M : BaseChange R C),
      (∀ x : D, f (embed M x) = (1 : F) ⊗ₜ[ℚ] x) ∧
      (∀ (t : F) (x : D), transfer R C (f.symm (t ⊗ₜ[ℚ] x)) = x * d₀ (T t)) := by
  obtain ⟨e,tm⟩ := R.tensor_coordinates F
  let C := fix.model (f.trans e)
  let M : BaseChange R C := ⟨rfl,rfl⟩
  have base (x : D) : f (embed M x) = (1 : F) ⊗ₜ[ℚ] x := by
    apply e.injective
    rw [tm,one_smul]
    exact embed_coordinates M x
  refine ⟨C,M,base,?_⟩
  intro t x
  have eq : f.symm (t ⊗ₜ[ℚ] x) = embed M x * e₀ t := by
    apply f.injective
    rw [AlgEquiv.apply_symm_apply,map_mul,base,f.commutes,← Algebra.commutes,
      ← Algebra.smul_def,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [eq,transfer_mul,transfer_scalar]

variable {R B} (M : BaseChange R B)
include M in
theorem opposite_base : BaseChange R.opposite B.opposite := ⟨M.left,M.right⟩

theorem opposite_embed (x : D) :
    embed (opposite_base M) (MulOpposite.op x) = MulOpposite.op (embed M x) := by
  apply B.opposite.equiv.injective
  rw [embed_coordinates]
  change _ = B.equiv (star (embed M x))
  rw [← embed_conjugate,embed_coordinates]
  rfl

end
end ACSP.Hermitian.Trace
