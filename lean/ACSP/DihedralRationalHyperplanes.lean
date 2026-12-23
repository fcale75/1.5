import ACSP.DihedralDisjointLines

/-! # Existence of a disjoint pair for the right Hermitian space -/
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
open QuaternionModel
open scoped TensorProduct

theorem definite_extension {R : QuaternionModel ℚ D} {B : QuaternionModel F E}
    (M : BaseChange R B) (defi : R.definite) : B.definite := by
  intro σ
  rw [M.left,M.right]
  exact defi (σ.comp (algebraMap ℚ F))

variable {V : Type} [AddCommGroup V] [Module Eᵐᵒᵖ V] (H : RightForm E V)
    {σ : F →+* ℝ}

theorem disjoint_hyperplanes (defi : R.definite) (fix : ScalarFixed F E)
    (f : E ≃ₐ[F] F ⊗[ℚ] D) (sig : H.signature σ) (size : 3 ≤ finrank Eᵐᵒᵖ V) :
    ∃ L₀ L₁ : Submodule Eᵐᵒᵖ V, finrank Eᵐᵒᵖ L₀ = 1 ∧ finrank Eᵐᵒᵖ L₁ = 1 ∧
      PositiveOn H.left σ L₀ ∧ PositiveOn H.left σ L₁ ∧ Separated H.left σ L₀ L₁ := by
  obtain ⟨C,M,_,_⟩ := tensor_base R fix f
  obtain ⟨u,a,s⟩ := (H.signature_left σ).mp sig
  obtain ⟨L,J,d,e,p,q,_,h⟩ :=
    disjoint_lines C.opposite (definite_extension (B := C) M defi) s (by omega)
  exact ⟨L,J,d,e,p,q,h⟩

end
end ACSP.Hermitian.Trace
