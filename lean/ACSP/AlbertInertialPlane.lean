import ACSP.OddInertialSurface
import ACSP.AlbertTamePlane

/-! # The two inertia comparisons on a quaternionic subplane of the Albert group -/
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

structure AlbertInertialPlane (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  central : Affine.centrality (rowWeights d) B.a B.b σ
  surface : Picard.InertialSurface B.a σ d
  transfer : ∃ (family : Set (LocalGroups.HeckeDataAt r.v)) (ι : PadicAlgCl 2 ≃+* ℂ),
    LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)).points family ∧
    LocalGroups.goodAttachment family ι ∧ LocalGroups.wildCompatibility family ι

variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 4200000 in
theorem AlbertInertialPlane.plane (h : AlbertInertialPlane d σ r norm) (hd : B.definite)
    (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val) :
    OddPlaneInput d σ r norm := by
  have pos : 0 < σ ((rowWeights d) 1).val := by
    change 0 < σ 1
    simp
  have higher := central_at_finite_place B (rowWeights d) σ norm
    (i := 0) (j := 1) neg pos ((from_affine B _ h.central).rank hd)
  have sep := h.surface.toral.separation neg other
  refine ⟨higher,Or.inl ((sep.fixed neg other).unitary (fun ν => (hd ν).1)),⟨QuadraticForms.quadraticReciprocity F⟩,?_⟩
  obtain ⟨family,e,t,g,m⟩ := h.transfer
  have level := r.level_of_transfer norm t g m
  obtain ⟨ι,input⟩ := RamifiedPrime.ComplexForms.tame r norm
    (RamifiedPrime.LevelForms.complex r norm hd level)
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.TameAttachment.compatibility
      (r := (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq input
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.TensorCompatibility.polynomial
      (r := (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq hd norm
      (Z₁).compact_normOne forms
  have wild : LocalGroups.CuspidalWild (Z₁).points
      (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.CuspidalSatake.wild Z₁ (LocalGroups.CuspidalPolynomial.satake (Z₁).points h)
  have moving := LocalGroups.CuspidalWild.moving
    (r := (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq
    (PlaneCoordinates.norm_of_line r.model Z₁) hd norm r.prime_odd r.ramified.decay wild
  have test : PlaneCoordinates.OddMoving r.model (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) ((S).actions s) ((S).plane_standard s) :=
    PlaneCoordinates.trace_cuspidal hd norm
      (moving.projective (Z₁).points (FiniteQuaternions.ordinary B)
        r.prime r.prime_odd r.over hd norm (Z₁).compact_normOne)
  exact test.forms

end
end ACSP.Arithmetic


