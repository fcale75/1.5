import ACSP.TypeAttachmentForms
import ACSP.RamifiedTranslations

/-! # Using inertial types at the odd division place -/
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



def InertialTransfer (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ∃ (T : DivisionTypes r.v r.completion.Carrier) (e : PadicAlgCl 2 ≃+* ℂ),
    TypeAttachment (r := r.divisionPlace)
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) T e ∧ TameTypes r.v T

variable {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)


theorem InertialTransfer.complex (hd : B.definite) (h : InertialTransfer r norm) :
    r.ComplexForms norm := by
  obtain ⟨T,e,attach,localTest⟩ := h
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact ⟨e,TypeAttachment.complex (r := r.divisionPlace) Z₁ T e hd norm attach localTest⟩

set_option maxHeartbeats 4200000 in
theorem RamifiedPrime.ComplexForms.projective (hd : B.definite) (input : r.ComplexForms norm) :
    TraceProjectiveGalois (Z₁).points r.divisionPlace := by
  obtain ⟨ι,input⟩ := RamifiedPrime.ComplexForms.tame r norm input
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have forms : LocalGroups.TensorCompatibility (Z₁).points ι
      r.divisionPlace :=
    LocalGroups.TameAttachment.compatibility
      (r := r.divisionPlace)
      (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq input
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      r.divisionPlace :=
    LocalGroups.TensorCompatibility.polynomial
      (r := r.divisionPlace)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq hd norm
      (Z₁).compact_normOne forms
  have wild : LocalGroups.CuspidalWild (Z₁).points
      r.divisionPlace :=
    LocalGroups.CuspidalSatake.wild Z₁ (LocalGroups.CuspidalPolynomial.satake (Z₁).points h)
  have moving := LocalGroups.CuspidalWild.moving
    (r := r.divisionPlace)
    (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq
    (PlaneCoordinates.norm_of_line r.model Z₁) hd norm r.prime_odd r.ramified.decay wild
  exact moving.projective (Z₁).points (FiniteQuaternions.ordinary B)
      r.prime r.prime_odd r.over hd norm (Z₁).compact_normOne

set_option maxHeartbeats 2800000 in
theorem InertialTransfer.translations (hd : B.definite) (h : InertialTransfer r norm) :
    r.Translations norm := by
  intro t pt s good odd ne a U cp full
  have moving := LocalGroups.TraceProjectiveGalois.projective
    (r := r.divisionPlace) (Z₁).points ((h.complex hd).projective hd) hd norm (Z₁).compact_normOne s good.some odd ne
  have comp : s.ComparisonAt (quadraticReciprocity F) (Z₁).points.diagonal.range r.divisionPlace U :=
    moving.comparison (squareFactors_range B (Z₁).points.diagonal) ne
    (ClassSet.SplitCoordinates.dilation a) cp full
  exact LocalGroups.Split.ComparisonAt.binary comp (FiniteQuaternions.ordinary B) cp ne r.prime r.prime_odd r.over r.ramified.decay

end
end ACSP.Arithmetic
