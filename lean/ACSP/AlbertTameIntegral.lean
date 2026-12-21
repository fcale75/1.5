import ACSP.AlbertLocalTheorem
import ACSP.AlbertTamePlane
import ACSP.AlbertOnePlace
import ACSP.LocalAbelianOrder

/-! # The exceptional integral kernel from the same tame comparison on the planes -/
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

private theorem scalar_continuity {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (a c : L) : ContinuousSMul L ℍ[L,a,c] := inferInstance

set_option maxHeartbeats 3100000 in
theorem albert_tame_invariance
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (CentralAway ρ z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertTamePlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      ∀ Λ : OpenSubgroup H, IsCompact (Λ : Set H) → PrimeInvariance ρ Λ) := by
  obtain ⟨w,z,ne,odd,⟨r,square⟩,P,div,⟨W⟩⟩ := Fiber.auxiliary T d dim (Fiber.anisotropic ξ pos)
  refine ⟨w,z,ne,odd,⟨r,square⟩,?_⟩
  intro central forms Λ cp
  have dense := albert_strong_by_reflections M d ξ pos dim neg
  have perfect : Group.IsPerfect Γ := Corner.rational_perfect M ξ pos dim neg other
  have : ContinuousSMul (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] := scalar_continuity P.a P.b
  have normal := albert_local_normal M d ξ pos dim z
  exact Fiber.albert_adelic_invariance T reg b P.model W dim dense square perfect
    normal central odd (Fiber.positive_norm pos) neg other (QuadraticForms.reduced_norm F)
    (fun A => (forms A).plane (A.definite (Fiber.positive_norm pos)) neg other) Λ cp


set_option maxHeartbeats 550000 in
theorem albert_tame_integral
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (CentralAway ρ z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertTamePlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      Fiber.integerConclusion T reg b (Finite (MeasurableMeta ρ))
        (Nat.card (MeasurableMeta ρ) = 2)) := by
  obtain ⟨w,z,ne,odd,square,h⟩ := albert_tame_invariance M d ξ pos dim neg other
  refine ⟨w,z,ne,odd,square,?_⟩
  intro central forms
  let U := Fiber.integralBox T reg b
  have := (Fiber.coordinates T reg b).second U.level U.level_compact
  have inv := h central forms U.level U.level_compact
  exact Fiber.integer_transfer T reg b _ _
    ⟨inv.finite_of_metaplectic U.level_compact,inv.order_two U.level_compact⟩

end
end ACSP.Arithmetic
