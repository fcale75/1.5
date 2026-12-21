import ACSP.BinaryPlane
import ACSP.RamifiedClassTables

/-! # A consequence of the trace comparison stated solely in terms of translations -/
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


def RamifiedPrime.Translations (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  BinaryShifts (FiniteQuaternions.localNorms B norm (FiniteQuaternions.ordinary B)).norms
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)).points.diagonal.range
    r.divisionPlace

variable {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 2800000 in
theorem RamifiedPrime.ClassTables.translations (hd : B.definite) (h : r.ClassTables norm) :
    r.Translations norm := by
  intro t pt s good odd ne a U cp full
  have moving := LocalGroups.TraceProjectiveGalois.projective
    (r := r.divisionPlace) (Z₁).points h.projective hd norm (Z₁).compact_normOne s good.some odd ne
  have comp : s.ComparisonAt (quadraticReciprocity F) (Z₁).points.diagonal.range r.divisionPlace U :=
    moving.comparison (squareFactors_range B (Z₁).points.diagonal) ne
    (ClassSet.SplitCoordinates.dilation a) cp full
  exact LocalGroups.Split.ComparisonAt.binary comp (FiniteQuaternions.ordinary B) cp ne r.prime r.prime_odd r.over r.ramified.decay

theorem WildTransfer.translations (hd : B.definite) (h : WildTransfer r norm) :
    r.Translations norm := (h.tables hd).translations hd

end
end ACSP.Arithmetic
