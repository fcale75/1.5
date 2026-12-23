import ACSP.DihedralTraceRight

/-! # Two reflections for a right Hermitian space over a totally real extension -/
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
open QuaternionModel MulOpposite
open scoped TensorProduct
variable [IsTotallyReal F] {V : Type} [AddCommGroup V] [Module Eᵐᵒᵖ V]
    (H : RightForm E V) {σ : F →+* ℝ} {L₀ L₁ : Submodule Eᵐᵒᵖ V}

theorem right_frame (defi : R.definite) (fix : ScalarFixed F E) (f : E ≃ₐ[F] F ⊗[ℚ] D)
    (sig : H.signature σ) (size : 3 ≤ finrank Eᵐᵒᵖ V)
    (left : PositiveOn H.left σ L₀) (right : PositiveOn H.left σ L₁)
    (sep : Separated H.left σ L₀ L₁) :
    ∃ (C : QuaternionModel F E) (M : BaseChange R C),
      (∀ x : D, f (embed M x) = (1 : F) ⊗ₜ[ℚ] x) ∧
      (∀ (t : F) (x : D), transfer R C (f.symm (t ⊗ₜ[ℚ] x)) = x * d₀ (T t)) ∧
      letI : Module Dᵐᵒᵖ V := overRationals (V := V) (opposite_base M)
      let H₀ := rationalForm (opposite_base M) H.left
      let j := auxiliaryGroup (opposite_base M) H.left
      (∃ (v : V) (c : ℚ), Signature H₀.addedLine (algebraMap ℚ ℝ) (v,0) c) ∧
      Function.Injective j ∧
      letI : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap ℚ Dᵐᵒᵖ).injective).mp inferInstance
      ∃ P : H₀.addedLine.UnitPair, Nonempty (P.Frame (finrank ℚ F * finrank Eᵐᵒᵖ V - 2)) ∧
        (∀ g : H.left.group, (∀ x ∈ L₀, g.val x = x) → Commute (j g) P.s₀) ∧
        (∀ g : H.left.group, (∀ x ∈ L₁, g.val x = x) → Commute (j g) (P.U * P.s₀)) := by
  obtain ⟨C,M,base,rule⟩ := tensor_base R fix f
  refine ⟨C,M,base,rule,?_⟩
  have : FiniteDimensional Eᵐᵒᵖ V := FiniteDimensional.of_finrank_pos (by omega)
  let : Module Dᵐᵒᵖ V := overRationals (V := V) (opposite_base M)
  obtain ⟨v,c,s⟩ := (H.signature_left σ).mp sig
  have d : R.opposite.definite := defi
  have law := PositiveNorms.model (QuadraticForms.reduced_norm ℚ) d (algebraMap ℚ ℝ)
  exact ⟨auxiliary_signature (opposite_base M) (scalar_action (opposite_base M)) s d,
    auxiliary_injective (opposite_base M) H.left (scalar_action (opposite_base M)),
    two_reflections (opposite_base M) H.left s left right sep d law size⟩

end
end ACSP.Hermitian.Trace
