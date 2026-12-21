import ACSP.AlbertFixedSurface
import ACSP.AlbertQuadratic
import ACSP.QuadraticKernel

/-! # The Albert group with only one ambient place inverted

Choose any z where -d is a square. The quaternionic division algebra
needed in the proof is chosen independently of this place.
-/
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

private theorem quaternion_scalar {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (a c : L) : ContinuousSMul L ℍ[L,a,c] := inferInstance

set_option maxHeartbeats 3100000 in
theorem albert_at_plane
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ v : Pl, CentralOrFull ((T v).points d))
    {z : Pl} {r : z.adicCompletion F}
    (square : r^2 = -algebraMap F (z.adicCompletion F) d.val)
    (central : CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertCuspidal d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have dense := albert_strong M d ξ pos dim neg localNormal
  have := (Fiber.coordinates T reg b).second Λ cp
  have perfect : Group.IsPerfect Γ := Corner.rational_perfect M ξ pos dim neg other
  obtain ⟨w,_,_,odd,_,P,div,⟨W⟩⟩ := Fiber.auxiliary T d dim (Fiber.anisotropic ξ pos)
  have : ContinuousSMul (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] := quaternion_scalar P.a P.b
  have inv := Fiber.albert_adelic_invariance T reg b P.model W dim dense square
    perfect (localNormal z) central odd (Fiber.positive_norm pos) neg other
    (QuadraticForms.reduced_norm F) (fun A =>
      (forms (A.definite (Fiber.positive_norm pos)) (A.odd_at odd)).plane) Λ cp
  exact inv.order_two cp size

set_option maxHeartbeats 3100000 in
theorem albert_one_place
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ v : Pl, CentralOrFull ((T v).points d))
    {z : Pl} {r : z.adicCompletion F}
    (square : r^2 = -algebraMap F (z.adicCompletion F) d.val)
    (central : CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertFixed d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  exact albert_at_plane M d ξ pos dim neg other localNormal square central size
    (fun hd w => (forms hd w).cuspidal hd neg other) Λ cp

set_option maxHeartbeats 3100000 in
theorem albert_one_inversion
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ v : Pl, CentralOrFull ((T v).points d))
    {z : Pl} {r : z.adicCompletion F}
    (square : r^2 = -algebraMap F (z.adicCompletion F) d.val)
    (higher : InvertedAt ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertFixed d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  exact albert_one_place M d ξ pos dim neg other localNormal square higher.centralAway
    size forms Λ cp

end
end ACSP.Arithmetic
