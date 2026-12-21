import ACSP.AlbertStrongReflection
import ACSP.AlbertAbProduct
import ACSP.AlbertFiniteImages
import ACSP.FiniteAtAbelian
import ACSP.AlbertOnePlace

/-! # The Albert group with abelian hypotheses after inversion -/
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

set_option maxHeartbeats 3100000 in
omit [IsTotallyReal F] in
theorem albert_no_local_quotients (dim : finrank F V = 8)
    (neg : ξ d.val < 0) :
    NoFiniteImages (Fiber.groups T reg b) := by
  obtain ⟨w,⟨P⟩⟩ := Fiber.rational_pair T d dim (Fiber.anisotropic ξ pos) (Fiber.tensor_dense M)
  have hd := P.definite (Fiber.positive_norm pos)
  have norm := (QuadraticForms.reduced_norm F).model hd ξ
  exact Fiber.local_no_finite_images T reg b P dim norm neg

private theorem quaternion_scalar {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (a c : L) : ContinuousSMul L ℍ[L,a,c] := inferInstance

set_option maxHeartbeats 3100000 in
theorem albert_planes_one_place
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (CentralOrFull ((T z).points d) → FiniteAbAway ρ z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertPlaneAb d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      ∀ Λ : OpenSubgroup H, IsCompact (Λ : Set H) → PrimeInvariance ρ Λ) := by
  obtain ⟨w,z,ne,odd,⟨r,square⟩,P,div,⟨W⟩⟩ := Fiber.auxiliary T d dim (Fiber.anisotropic ξ pos)
  refine ⟨w,z,ne,odd,⟨r,square⟩,?_⟩
  intro normal fin forms Λ cp
  have dense := albert_strong_by_reflections M d ξ pos dim neg
  have perfect : Group.IsPerfect Γ := Corner.rational_perfect M ξ pos dim neg other
  have : ContinuousSMul (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] := quaternion_scalar P.a P.b
  have higher := fin.abelian dense (albert_no_local_quotients M d ξ pos dim neg)
  exact Fiber.albert_abelian_adelic T reg b P.model W dim dense square perfect
    normal higher odd (Fiber.positive_norm pos) neg other (QuadraticForms.reduced_norm F)
    forms Λ cp


local notation "L" => Fiber.groups T reg b

set_option maxHeartbeats 3100000 in
theorem albert_one_normal_place
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (CentralOrFull ((T z).points d) → FiniteAbAway ρ z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertPlaneAb d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      ∀ (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)),
        (Finite (LocalH2 ((L).G z)) → Finite (Ab (congruence ρ Λ cp).ker)) ∧
        (Nat.card (MeasurableMeta ρ) = 2 →
          Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧
            Finite (Ab (congruence ρ Λ cp).ker))) := by
  obtain ⟨w,z,ne,odd,square,h⟩ := albert_planes_one_place M d ξ pos dim neg other
  refine ⟨w,z,ne,odd,square,?_⟩
  intro normal fin forms Λ cp
  have := (Fiber.coordinates T reg b).second Λ cp
  have inv := h normal fin forms Λ cp
  exact ⟨inv.finite_at_abelian cp normal fin,inv.order_two cp⟩

end
end ACSP.Arithmetic

