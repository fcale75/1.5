import ACSP.AlbertSelectedPlanes

/-! # ACSP and the order of the abelianization for the Albert group -/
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

local notation "L" => Fiber.groups T reg b

set_option maxHeartbeats 3100000 in
theorem albert_abelian_inversion
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ v : Pl, CentralOrFull ((T v).points d)) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (FiniteAbAway ρ z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertPlaneAb d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      ∀ (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)),
        (Finite (LocalH2 ((L).G z)) → Finite (Ab (congruence ρ Λ cp).ker)) ∧
        (Nat.card (MeasurableMeta ρ) = 2 →
          Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧
            Finite (Ab (congruence ρ Λ cp).ker))) := by
  obtain ⟨w,z,ne,odd,square,h⟩ := albert_selected_planes M d ξ pos dim neg other localNormal
  refine ⟨w,z,ne,odd,square,?_⟩
  intro fin forms Λ cp
  have := (Fiber.coordinates T reg b).second Λ cp
  have inv := h fin forms Λ cp
  exact ⟨inv.finite_at_abelian cp (localNormal z) fin,inv.order_two cp⟩

end
end ACSP.Arithmetic
