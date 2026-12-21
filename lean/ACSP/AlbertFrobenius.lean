import ACSP.QualitativeChebotarev
import ACSP.AlbertRational

/-! # The Albert group using the proved Frobenius theorem for each plane -/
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

variable [Subsingleton (F →+* ℝ)]
local notation "recip" => FiniteIdeles.RationalPlace.reciprocity (FiniteIdeles.arithmeticPrimes F)
  (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions)

structure RationalPlaneData (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  higher : ∀ v, CentralAway δ v
  ball : Picard.BallVanishing B.a
  attachments : PlaneCoordinates.OddAttachments r.model
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s) (FiniteIdeles.arithmeticPrimes F) recip

variable {d σ}

theorem RationalPlaneData.plane {r : RamifiedPrime B} {norm : B.NormTheorem}
    (h : RationalPlaneData d r norm) :
    AlbertPlaneForms d σ r norm (FiniteIdeles.arithmeticPrimes F) recip :=
  ⟨h.higher,Or.inr ⟨inferInstance,h.ball⟩,h.attachments⟩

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


set_option maxHeartbeats 2500000 in
theorem albert_frobenius
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (norms : PositiveNorms F)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r (norms.model hd ξ) (FiniteIdeles.arithmeticPrimes F) cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have dense := albert_strong M d ξ pos dim neg localNormal
  have perf : Group.IsPerfect Γ := Corner.rational_perfect M ξ pos dim neg other
  have := (Fiber.coordinates T reg b).second Λ cp
  have inv := Fiber.albert_from_centrality T b ξ pos dim neg other dense localNormal perf
    higher norms (fun hd r => (forms hd r).plane
      (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions) hd) Λ cp
  exact inv.order_two cp size

set_option maxHeartbeats 2500000 in
theorem albert_rational_frobenius [Subsingleton (F →+* ℝ)]
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      RationalPlaneData d r ((positive_of_one_place ξ).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have other (ν : F →+* ℝ) (ne : ν ≠ ξ) : 0 < ν d.val :=
    (ne (Subsingleton.elim _ _)).elim
  have dense := albert_strong M d ξ pos dim neg localNormal
  have perf : Group.IsPerfect Γ := Corner.rational_perfect M ξ pos dim neg other
  have := (Fiber.coordinates T reg b).second Λ cp
  have inv := Fiber.albert_from_centrality T b ξ pos dim neg other dense localNormal perf
    higher (positive_of_one_place ξ)
    (fun hd r => ((forms hd r).plane (σ := ξ)).plane
      (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions) hd) Λ cp
  exact inv.order_two cp size

end
end ACSP.Arithmetic
