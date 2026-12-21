import ACSP.OddBernstein
import ACSP.AlbertPlaneCharacters

/-! # Odd ramification for the planes of the Albert group -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel Cayley.Double
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fˣ} {σ : F →+* ℝ}

local notation "N" => FiniteIsometries.groups B (rowWeights d)
local notation "S" => FiniteIsometries.factors B (rowWeights d)
local notation "s" => FiniteIsometries.standard B (rowWeights d)
local notation "δ" => FiniteIsometries.diagonal B (rowWeights d)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable [IsTotallyReal F] (d σ)


open FiniteIsometries Detection
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
  FiniteIdeles.proper

structure AlbertPlaneAb (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  division : FiniteAbAway δ r.v
  split : UnboundedPlaces B (FiniteAbAway δ)
  surface : Picard.FixedBernsteinSurface B.a σ d
  forms : ∃ ι : PadicAlgCl 2 ≃+* ℂ, LocalGroups.TensorCompatibility
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)).points ι
    (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units

variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 3000000 in
omit [IsTotallyReal F] in
theorem AlbertPlaneAb.moving (h : AlbertPlaneAb d σ r norm) (hd : B.definite) :
    PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s) := by
  obtain ⟨ι,forms⟩ := h.forms
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.TensorCompatibility.polynomial
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq hd norm
      (Z₁).compact_normOne forms
  have wild : LocalGroups.CuspidalWild (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.CuspidalSatake.wild Z₁ (LocalGroups.CuspidalPolynomial.satake (Z₁).points h)
  have moving := LocalGroups.CuspidalWild.moving
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq
    (PlaneCoordinates.norm_of_line r.model Z₁) hd norm r.prime_odd r.ramified.decay wild
  exact PlaneCoordinates.trace_cuspidal hd norm
    (moving.projective (Z₁).points (FiniteQuaternions.ordinary B)
      r.prime r.prime_odd r.over hd norm (Z₁).compact_normOne)

end
end ACSP.Arithmetic
