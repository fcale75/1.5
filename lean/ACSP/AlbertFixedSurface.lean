import ACSP.AlbertStrong
import ACSP.AlbertInvariance
import ACSP.FixedLocalization

/-! # Theorem B for the Albert group with strong approximation proved
For each quaternionic plane use the fixed ternary form (d,1,1) over its CM field.
-/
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

structure AlbertFixed (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  higher : ∀ v, CentralAway δ v
  surface : Picard.FixedLocalization B.a σ d
  attachments : PlaneCoordinates.OddCuspidal r.model
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s)

variable {d σ}

theorem AlbertFixed.cuspidal {r : RamifiedPrime B} {norm : B.NormTheorem}
    (h : AlbertFixed d σ r norm) (hd : B.definite)
    (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val) :
    AlbertCuspidal d σ r norm :=
  ⟨h.higher,Or.inl ((h.surface.fixed neg other).unitary (fun ν => (hd ν).1)),h.attachments⟩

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
theorem albert_central_surface
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (central : ∀ z : Pl, CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertFixed d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have dense := albert_strong M d ξ pos dim neg localNormal
  have := (Fiber.coordinates T reg b).second Λ cp
  have inv := Fiber.albert_from_centrality T b ξ pos dim neg other dense localNormal
    (Corner.rational_perfect M ξ pos dim neg other) central (QuadraticForms.reduced_norm F)
    (fun hd r => ((forms hd r).cuspidal hd neg other).plane) Λ cp
  exact inv.order_two cp size

set_option maxHeartbeats 2500000 in
theorem albert_fixed_surface
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, InvertedAt ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertFixed d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  exact albert_central_surface M d ξ pos dim neg other localNormal
    (fun z => (higher z).centralAway) size forms Λ cp

end
end ACSP.Arithmetic
