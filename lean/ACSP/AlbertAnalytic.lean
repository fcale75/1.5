import ACSP.OddAnalytic
import ACSP.PlaneFiniteAdelic
import ACSP.AlbertFiniteBetti

/-! # The Albert model with the full analytic tower on each quaternionic plane -/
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

structure AlbertAnalyticPlane (centres : Picard.PELSpectrum F) (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  central : Affine.centrality (rowWeights d) B.a B.b σ
  surface : Picard.PELAnalyticSurface B.a σ d centres
  forms : OddTransfer r norm

variable {centres : Picard.PELSpectrum F}
variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 4200000 in
omit [IsTotallyReal F] in
theorem OddTransfer.plane_forms (hd : B.definite) (input : OddTransfer r norm) :
    PlaneCoordinates.OddMoving r.model (Z₁) ((S).actions s) ((S).plane_standard s) := by
  have level := OddTransfer.level r norm hd input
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
  exact PlaneCoordinates.trace_cuspidal hd norm
    (moving.projective (Z₁).points (FiniteQuaternions.ordinary B)
      r.prime r.prime_odd r.over hd norm (Z₁).compact_normOne)

set_option maxHeartbeats 4200000 in
theorem AlbertAnalyticPlane.plane (h : AlbertAnalyticPlane d σ centres r norm) (hd : B.definite)
    (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val) :
    OddPlaneInput d σ r norm := by
  have pos : 0 < σ ((rowWeights d) 1).val := by
    change 0 < σ 1
    simp
  have higher := central_at_finite_place B (rowWeights d) σ norm
    (i := 0) (j := 1) neg pos ((from_affine B _ h.central).rank hd)
  have sep := h.surface.separation neg other
  refine ⟨higher,Or.inl ((sep.fixed neg other).unitary (fun ν => (hd ν).1)),⟨QuadraticForms.quadraticReciprocity F⟩,?_⟩
  exact (OddTransfer.plane_forms (d := d) hd h.forms).forms

end
end ACSP.Arithmetic



namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "S" => albert_scalar M
local notation "Γ" => automorphisms (weights d) S
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b
local notation "H" => LocalGroups.H (Fiber.groups T reg b)



open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation


local notation "allMeta" => MeasurableMeta (MonoidHom.prod ρ (RealFiber.diagonal M d reg))
open scoped Classical

set_option maxHeartbeats 2800000 in
theorem albert_analytic
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (central : ∀ z : Pl, AlbertRankCentrality M d ξ pos z)
    (centres : Picard.PELSpectrum F)
    (planes : ∀ (w : Pl) (odd : (2 : 𝓞 F) ∉ w.asIdeal)
        (A : Composition.Subplane M (algebraMap F (w.adicCompletion F))),
      AlbertAnalyticPlane d ξ centres (A.odd_at odd)
        ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ))
    (mp : Nat.card (metaplecticKernel (MonoidHom.prod ρ (RealFiber.diagonal M d reg))) = 2) :
    Principal.ModelOrderTwo (Fiber.integralModel T reg b) := by
  obtain ⟨w,z,_,odd,_,applyAt⟩ := albert_plane_places M d ξ pos dim neg other
  have result := applyAt (central z) (fun A =>
    (planes w odd A).plane (A.definite (Fiber.positive_norm pos)) neg other)
  apply (Principal.model_order_two_iff (Fiber.integralModel T reg b)).mpr
  exact (result.2.2 ((FiniteIsometries.Affine.dual_iff_two (F := F) _).mpr mp)).1

end
end ACSP.Arithmetic


