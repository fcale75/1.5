import ACSP.DihedralRightConclusion
import ACSP.TheoremBQuaternionicCases

/-! # The two congruence subgroup properties after extension of the ground field -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Trace Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance 2000] MulOpposite.instAlgebra
noncomputable section
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {R : QuaternionModel ℚ D} (hr : R.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), R.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)
variable [NeZero (2 : k)] {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    {F E V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing E] [StarRing E] [Algebra F E] [AddCommGroup V]
    [Module Eᵐᵒᵖ V] (H : RightForm E V) {σ : F →+* ℝ}
open IntegralRows Principal
open scoped TensorProduct
variable (A : Type) [CommRing A] [HopfAlgebra ℤ A] [Algebra.FiniteType ℤ A]
    (model : AffineGroup.matrixModel A (definingAction H.left))
local notation "C" => AffineGroup.congruenceKernel A

include model in
omit [Fact r.Prime] [Fact (2 < r)] [IsTotallyReal F] in
set_option maxHeartbeats 2000000 in
theorem Conclusion.quotient (h : Conclusion H σ r) :
    Infinite C ∧ ∃ q : C →* Target r, Continuous q ∧ Function.Surjective q := by
  obtain ⟨fd,m,dim,u,a,s,B,norm,all,models⟩ := h
  let W := standardBox B.opposite (Fin 3 ⊕ Fin m) (s.diagonal m)
  obtain ⟨d,_⟩ := all W.level W.level_compact
  obtain ⟨inf,⟨e⟩,signed⟩ := models A model
  obtain ⟨q,ct,sur,_⟩ := signed e d
  exact ⟨inf,q,ct,sur⟩

include hr ram inputs k₀ model in
set_option maxHeartbeats 2900000 in
theorem tensor_models (fix : ScalarFixed F E) (f : E ≃ₐ[F] F ⊗[ℚ] D)
    (sig : H.signature σ) (size : 3 ≤ finrank Eᵐᵒᵖ V)
    (aux : OmittedSplit ℚ) (omitF : OmittedSplit F) (mp : TheoremB.allPlacesC F)
    (nh : ¬ Hamilton F E) (planes : TheoremB.arithmeticC F) (surface : TheoremB.spectralInputs F)
    (odd : TheoremB.oddPlaceInputs F) (two : TheoremB.ParityInputs F) :
    TheoremB.conclusion A ∧ Infinite C ∧
      ∃ q : C →* Target r, Continuous q ∧ Function.Surjective q := by
  obtain ⟨B,M,_,_⟩ := tensor_base R fix f
  have h := right_base hr ram inputs k₀ H B M sig size aux omitF mp
  refine ⟨?_,Conclusion.quotient H A model h⟩
  have real := B.definite_iff_tensor.mp (definite_extension M hr)
  have form : TheoremB.quaternionicModel σ A :=
    ⟨E,inferInstance,inferInstance,inferInstance,V,inferInstance,inferInstance,H,
      fix,quaternion_rank (B := B),real,nh,sig,size,model⟩
  exact TheoremB.quaternionic_cases A form planes mp surface odd two

end
end ACSP.Arithmetic.Dihedral
