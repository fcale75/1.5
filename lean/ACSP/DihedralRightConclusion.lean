import ACSP.DihedralBaseModels
import ACSP.DihedralRightFrame

/-! # The signed quotient for right Hermitian forms over the tensor product -/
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

/-- In one orthogonal basis we obtain the geometry theorem at every compact
open level. At the standard level we also identify the kernel for every
finite type integral model and retain the same metaplectic character. -/
def Conclusion (σ : F →+* ℝ) (r : ℕ) : Prop :=
  ∃ (_ : FiniteDimensional Eᵐᵒᵖ V) (m : ℕ) (dim : 3 + m = finrank Eᵐᵒᵖ V)
    (u : V) (a : F) (s : Signature H.left σ u a) (B : QuaternionModel F E)
    (norm : B.opposite.NormTheorem),
    let ρ := isometryDiagonal s norm dim
    (∀ U : OpenSubgroup (FiniteIsometries.groups B.opposite (s.diagonal m)).H, IsCompact (U : Set (FiniteIsometries.groups B.opposite (s.diagonal m)).H) →
      Geometry H.left σ r ρ U) ∧
    Models H.left r ρ (standardBox B.opposite (Fin 3 ⊕ Fin m) (s.diagonal m)).level

include hr ram inputs k₀ in
set_option maxHeartbeats 3800000 in
theorem right_base (B : QuaternionModel F E) (M : BaseChange R B)
    (sig : H.signature σ) (size : 3 ≤ finrank Eᵐᵒᵖ V)
    (aux : OmittedSplit ℚ) (omitF : OmittedSplit F) (mp : TheoremB.allPlacesC F) :
    Conclusion H σ r := by
  have : FiniteDimensional Eᵐᵒᵖ V := FiniteDimensional.of_finrank_pos (by omega)
  have : CharZero Eᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Eᵐᵒᵖ).injective).mp inferInstance
  have : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap ℚ Dᵐᵒᵖ).injective).mp inferInstance
  obtain ⟨m,dim⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨u,a,s⟩ := (H.signature_left σ).mp sig
  have hd : B.opposite.definite := definite_extension (B := B) M hr
  let law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  refine ⟨inferInstance,m,dim.symm,u,a,s,B,law,?_,?_⟩
  · exact base_geometry hr ram inputs k₀ (opposite_base M) s hd dim.symm aux omitF mp
  exact (base_models hr ram inputs k₀ (opposite_base M) s hd dim.symm aux omitF mp).2

include hr ram inputs k₀ in
theorem right_tensor (fix : ScalarFixed F E) (f : E ≃ₐ[F] F ⊗[ℚ] D)
    (sig : H.signature σ) (size : 3 ≤ finrank Eᵐᵒᵖ V)
    (aux : OmittedSplit ℚ) (omitF : OmittedSplit F) (mp : TheoremB.allPlacesC F) :
    Conclusion H σ r := by
  obtain ⟨B,M,_,_⟩ := tensor_base R fix f
  exact right_base hr ram inputs k₀ H B M sig size aux omitF mp

end
end ACSP.Arithmetic.Dihedral
