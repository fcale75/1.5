import ACSP.PicardWildTraces
import ACSP.AlbertAllPlaces
import ACSP.OddInertialSurface
import ACSP.AlbertTamePlane

/-! # Traces on wild inertia at two primes on a quaternionic subplane of the Albert group -/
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

structure AlbertTracePlane (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  central : Affine.centrality (rowWeights d) B.a B.b σ
  surface : Picard.WildTraceSurface B.a σ d
  transfer : ∃ (family : Set (LocalGroups.HeckeDataAt r.v)) (ι : PadicAlgCl 2 ≃+* ℂ),
    LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)).points family ∧
    LocalGroups.goodAttachment family ι ∧ LocalGroups.wildCompatibility family ι

variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 4200000 in
theorem AlbertTracePlane.plane (h : AlbertTracePlane d σ r norm) (hd : B.definite)
    (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val) :
    OddPlaneInput d σ r norm := by
  have pos : 0 < σ ((rowWeights d) 1).val := by
    change 0 < σ 1
    simp
  have higher := central_at_finite_place B (rowWeights d) σ norm
    (i := 0) (j := 1) neg pos ((from_affine B _ h.central).rank hd)
  have sep := h.surface.separation neg other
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


/-! # The exceptional case of Theorem B using wild traces

AlbertAllConclusion includes the isomorphism of the abelianized kernel
with Z/2 under the all-place metaplectic calculation.
The first assertion chooses two distinct places. The quaternionic
subplanes used in the proof are division at w. Centrality for the
ambient group is used at z, where the proof constructs a split line. -/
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


private theorem plane_trace_scalars {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (a c : L) : ContinuousSMul L ℍ[L,a,c] := inferInstance

set_option maxHeartbeats 4100000 in
theorem albert_trace_places
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (AlbertRankCentrality M d ξ pos z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertTracePlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      AlbertAllConclusion M d ξ pos) := by
  obtain ⟨w,z,ne,odd,⟨r,square⟩,P,div,⟨W⟩⟩ := Fiber.auxiliary T d dim (Fiber.anisotropic ξ pos)
  refine ⟨w,z,ne,odd,⟨r,square⟩,?_⟩
  intro ranks forms
  have central := ranks (real_albert_line M d ξ neg) (finite_albert_line M d z square)
  apply albert_invariance_all_places M d ξ pos dim
  intro Λ cp
  have dense := albert_strong_by_reflections M d ξ pos dim neg
  have perfect : Group.IsPerfect Γ := Corner.rational_perfect M ξ pos dim neg other
  have : ContinuousSMul (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] := plane_trace_scalars P.a P.b
  have normal := albert_local_normal M d ξ pos dim z
  exact Fiber.albert_adelic_invariance T reg b P.model W dim dense square perfect
    normal central odd (Fiber.positive_norm pos) neg other (QuadraticForms.reduced_norm F)
    (fun A => (forms A).plane (A.definite (Fiber.positive_norm pos)) neg other) Λ cp



set_option maxHeartbeats 1800000 in
theorem albert_from_wild_traces
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (central : ∀ z : Pl, AlbertRankCentrality M d ξ pos z)
    (planes : ∀ (w : Pl) (odd : (2 : 𝓞 F) ∉ w.asIdeal)
        (A : Composition.Subplane M (algebraMap F (w.adicCompletion F))),
      AlbertTracePlane d ξ (A.odd_at odd)
        ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) :
    AlbertAllConclusion M d ξ pos := by
  obtain ⟨w,z,_,odd,_,applyAt⟩ := albert_trace_places M d ξ pos dim neg other
  exact applyAt (central z) (planes w odd)

end
end ACSP.Arithmetic
