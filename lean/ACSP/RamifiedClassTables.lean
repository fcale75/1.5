import ACSP.ClassSetTraceTables
import ACSP.TheoremBTameQuotients

/-! # The odd division hypothesis stated on definite class sets -/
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


open LocalGroups RealIsometries QuadraticForms


def RamifiedPrime.ClassTables (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ClassSetTables (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)).points
    r.divisionPlace

variable {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

theorem RamifiedPrime.ClassTables.projective (h : r.ClassTables norm) :
    TraceProjectiveGalois (Z₁).points r.divisionPlace :=
  (tables_iff (r := r.divisionPlace) (Z₁).points (FiniteQuaternions.ordinary B) r.odd).mp h

set_option maxHeartbeats 4200000 in
theorem PrimeComparison.tables (hd : B.definite) (input : PrimeComparison r norm) :
    r.ClassTables norm := by
  apply (tables_iff (r := r.divisionPlace) (Z₁).points (FiniteQuaternions.ordinary B) r.odd).mpr
  obtain ⟨ι,input⟩ := RamifiedPrime.ComplexForms.tame r norm (input.complex hd)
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

theorem WildTransfer.tables (hd : B.definite) (input : WildTransfer r norm) :
    r.ClassTables norm := input.primes.tables hd

end
end ACSP.Arithmetic
