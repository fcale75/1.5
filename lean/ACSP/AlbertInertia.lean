import ACSP.AlbertInertialPlane
import ACSP.AlbertAllPlaces

/-! # The exceptional case of Theorem B using the inertial comparison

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


private theorem plane_scalars {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (a c : L) : ContinuousSMul L ℍ[L,a,c] := inferInstance

set_option maxHeartbeats 4100000 in
theorem albert_inertial_places
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (AlbertRankCentrality M d ξ pos z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertInertialPlane d ξ (A.odd_at odd)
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
  have : ContinuousSMul (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] := plane_scalars P.a P.b
  have normal := albert_local_normal M d ξ pos dim z
  exact Fiber.albert_adelic_invariance T reg b P.model W dim dense square perfect
    normal central odd (Fiber.positive_norm pos) neg other (QuadraticForms.reduced_norm F)
    (fun A => (forms A).plane (A.definite (Fiber.positive_norm pos)) neg other) Λ cp



set_option maxHeartbeats 1800000 in
theorem albert_from_inertia
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (central : ∀ z : Pl, AlbertRankCentrality M d ξ pos z)
    (planes : ∀ (w : Pl) (odd : (2 : 𝓞 F) ∉ w.asIdeal)
        (A : Composition.Subplane M (algebraMap F (w.adicCompletion F))),
      AlbertInertialPlane d ξ (A.odd_at odd)
        ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) :
    AlbertAllConclusion M d ξ pos := by
  obtain ⟨w,z,_,odd,_,applyAt⟩ := albert_inertial_places M d ξ pos dim neg other
  exact applyAt (central z) (planes w odd)

end
end ACSP.Arithmetic
