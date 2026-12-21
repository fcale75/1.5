import ACSP.HilbertJacquetLanglands
import ACSP.AlgebraicTransfer
import ACSP.PadicComplexIso

/-! # Separate inputs for the automorphic step of Theorem B

The set of parallel weight two cuspidal families, local Langlands and
local Jacquet–Langlands are shared between the indicated theorems.
Their existence and the four assertions are external. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module


open ClassSet LocalGroups RealIsometries QuadraticForms




def HilbertOddInputs (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (jl : DivisionJL r.v r.completion.Carrier),
    GlobalJL (r := r.divisionPlace)
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) forms jl ∧
    PrincipalParameter ll ∧
    (∀ e : PadicAlgCl 2 ≃+* ℂ, HilbertCompatibility forms ll e) ∧
    DivisionJL.depth ll jl

variable {r : RamifiedPrime B} {norm : B.NormTheorem}

set_option maxHeartbeats 4800000
theorem HilbertOddInputs.transfer (h : HilbertOddInputs r norm) : AlgebraicTransfer r norm := by
  obtain ⟨forms,ll,jl,transfer,principal,newton,depth⟩ := h
  obtain ⟨e⟩ := padic_complex 2
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  refine ⟨transferredTypes ll jl,e,?_,?_⟩
  · exact GlobalJL.local_global (r := r.divisionPlace) transfer
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) principal (newton e)
  exact DivisionJL.depth.tame r.completion.model r.completion.norm_eq depth

end
end ACSP.Arithmetic
