import ACSP.AlbertLocalNormal
import ACSP.AlbertOneNormalPlace
import ACSP.AlbertIntegralTransfer

/-! # Theorem B for Albert groups without a local normal subgroup hypothesis -/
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

omit [IsTotallyReal F] in
include ξ pos in
theorem albert_local_normal (dim : finrank F V = 8) (z : Pl) :
    CentralOrFull ((T z).points d) :=
  Corner.local_normal (d := Fiber.weight d z) z (T z).N
    ((T z).dim.symm.trans dim) ((T z).e.nondegenerate (T z).dim reg)

set_option maxHeartbeats 470000 in
theorem albert_local_theorem
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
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
  exact (albert_one_normal_place M d ξ pos dim neg other).elim fun w h =>
    h.elim fun z k => k.2.elim fun odd l =>
      ⟨w,z,k.1,odd,l.1,l.2 (albert_local_normal M d ξ pos dim z)⟩

set_option maxHeartbeats 550000 in
theorem albert_integer_theorem
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (FiniteAbAway ρ z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertPlaneAb d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      Fiber.integerConclusion T reg b (Finite (LocalH2 ((L).G z)))
        (Nat.card (MeasurableMeta ρ) = 2)) := by
  exact (albert_local_theorem M d ξ pos dim neg other).elim fun w h =>
    h.elim fun z k => k.2.elim fun odd l =>
    ⟨w,z,k.1,odd,l.1,fun fin forms =>
      Fiber.integer_transfer T reg b (Finite (LocalH2 ((L).G z)))
    (Nat.card (MeasurableMeta ρ) = 2) (l.2 fin forms (LocalGroups.Box.level (Fiber.integralBox T reg b))
      (LocalGroups.Box.level_compact (Fiber.integralBox T reg b)))⟩

end
end ACSP.Arithmetic

