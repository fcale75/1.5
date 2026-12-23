import ACSP.OddDepthFromFactors
import ACSP.OddPlaceInputs

/-! # The input at one odd division place

The Galois comparison is used for a single identification of coefficient
fields. Only the ratio of epsilon factors is needed at the division place. -/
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




open FiniteIdeles OddDivision

def OddEpsilonInputs (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (jl : DivisionJL r.v r.completion.Carrier),
    GlobalJL (r := r.divisionPlace)
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) forms jl ∧
    PrincipalParameter ll ∧
    (∃ e : PadicAlgCl 2 ≃+* ℂ, weightTwoAway forms ll e) ∧
    DivisionJL.epsilon r.completion.model ll jl

variable {r : RamifiedPrime B} {norm : B.NormTheorem}

set_option maxHeartbeats 4800000 in
theorem OddEpsilonInputs.transfer (h : OddEpsilonInputs r norm) :
    AlgebraicTransfer r norm := by
  obtain ⟨forms,ll,jl,tr,sph,⟨e,gal⟩,cmp⟩ := h
  have odd := (FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact ⟨transferredTypes ll jl,e,
    GlobalJL.local_global (r := r.divisionPlace) tr odd sph gal.matches,
    DivisionJL.epsilon.tame r.completion.model r.completion.norm_eq odd cmp⟩

end
end ACSP.Arithmetic
