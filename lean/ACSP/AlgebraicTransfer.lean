import ACSP.LocalGlobalTypes
import ACSP.InertialTransfer

/-! # One local model for both Galois comparison and depth -/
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



def AlgebraicTransfer (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop :=
  ∃ (T : DivisionTypes r.v r.completion.Carrier) (e : PadicAlgCl 2 ≃+* ℂ),
    LocalGlobalTypes (r := r.divisionPlace)
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) T e ∧ TameTypes r.v T

variable {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)


theorem AlgebraicTransfer.inertial (h : AlgebraicTransfer r norm) : InertialTransfer r norm := by
  obtain ⟨T,e,attach,tame⟩ := h
  exact ⟨equivalentTypes T,e,LocalGlobalTypes.attachment (r := r.divisionPlace) Z₁ T e attach,
    tame.equivalent⟩

end
end ACSP.Arithmetic
