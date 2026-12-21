import ACSP.RealAlbertSimply

/-! # The all-place metaplectic comparison for the Albert group -/
namespace ACSP.Kernel
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L] [TopologicalSpace G]
    [TopologicalSpace L] [SecondCountableTopology L]

/-- Inflation is injective regardless of the fundamental group at infinity. -/
theorem finite_order_dvd_all (ρ : R →* G) (σ : R →* L) :
    Nat.card (MeasurableMeta ρ) ∣ Nat.card (MeasurableMeta (ρ.prod σ)) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  unfold MeasurableMeta
  rw [← BorelSpace.measurable_eq (α := G × L)]
  exact AddSubgroup.card_dvd_of_injective (finiteInflation ρ σ) (finiteInflation_injective ρ σ)

end
end ACSP.Kernel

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


local notation "realDiag" => RealFiber.diagonal M d reg
local notation "allMeta" => MeasurableMeta (MonoidHom.prod ρ realDiag)
open scoped Classical
local notation "C₀" => MonoidHom.ker (Principal.projection
  (Principal.MatrixLevels.action (Fiber.matrixLevels T reg b)))

def AlbertAllConclusion : Prop :=
    (Nat.card (Ab C₀) ∣ Nat.card allMeta) ∧
    Fiber.integerConclusion T reg b (Finite allMeta)
      (Nonempty (allMeta ≃+ RootDual F))

set_option maxHeartbeats 1400000 in
theorem albert_invariance_all_places (dim : finrank F V = 8)
    (h : ∀ Λ : OpenSubgroup H, IsCompact (Λ : Set H) → PrimeInvariance ρ Λ) :
    AlbertAllConclusion M d ξ pos := by
  unfold AlbertAllConclusion
  let U := Fiber.integralBox T reg b
  have := (Fiber.coordinates T reg b).second U.level U.level_compact
  have inv := h U.level U.level_compact
  have sc (τ : F →+* ℝ) := ((RealFiber.completed M τ).topologies d).1
  have dv := finite_order_dvd_all ρ (realDiag)
  constructor
  · change Nat.card (Ab C₀) ∣ Nat.card allMeta
    rw [Fiber.integer_kernel_eq T reg b]
    exact (inv.dvd_metaplectic U.level_compact).trans dv
  apply Fiber.integer_transfer
  constructor
  · intro fin
    apply inv.finite_of_metaplectic U.level_compact
    exact Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' dv)
  · intro pr
    have simply (τ : F →+* ℝ) : SimplyConnectedSpace ((RealFiber.completed M τ).points d) :=
      RealFiber.simply M τ (pos τ) dim d
    have compact (τ : F →+* ℝ) := ((RealFiber.completed M τ).topologies d).2.1
    have path (τ : F →+* ℝ) := ((RealFiber.completed M τ).topologies d).2.2
    have : SimplyConnectedSpace (RealFiber.full M d) := RealIsometries.simply_connected_pi
    exact inv.order_two U.level_compact (finite_metaplectic ρ (realDiag) pr)

set_option maxHeartbeats 950000 in
theorem albert_all_places
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (AlbertRankCentrality M d ξ pos z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertTamePlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      AlbertAllConclusion M d ξ pos) := by
  obtain ⟨w,z,ne,odd,⟨r,square⟩,h⟩ := albert_tame_invariance M d ξ pos dim neg other
  refine ⟨w,z,ne,odd,⟨r,square⟩,?_⟩
  intro central forms
  exact albert_invariance_all_places M d ξ pos dim
    (h (central (real_albert_line M d ξ neg) (finite_albert_line M d z square)) forms)

end
end ACSP.Arithmetic
