import ACSP.ComplexGalois
import ACSP.RamifiedPrime
import ACSP.BinaryStandard

/-! # The Galois input depends only on the quaternion algebra and the ramified prime -/
namespace ACSP.Arithmetic.RamifiedPrime
open NumberField Hermitian Hermitian.QuaternionModel FiniteQuaternions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}
    (r : RamifiedPrime B) (norm : B.NormTheorem)

local notation "J" => algebras B norm (ordinary B)

def divisionPlace : (groups B).Place r.completion.Carrierˣ :=
  ⟨r.v,r.model.units⟩

def ComplexForms : Prop :=
  ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.ComplexGalois (J).points r.divisionPlace e

theorem ComplexForms.tame (h : r.ComplexForms norm) :
    ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.TameAttachment (r := r.divisionPlace)
      (alg := r.completion.algebra) r.completion.model (J) e := by
  obtain ⟨e,forms⟩ := h
  exact ⟨e,LocalGroups.ComplexGalois.tame (r := r.divisionPlace)
    (alg := r.completion.algebra) r.completion.model (J) r.completion.norm_eq forms⟩

end
end ACSP.Arithmetic.RamifiedPrime
