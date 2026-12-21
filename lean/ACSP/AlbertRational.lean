import ACSP.AlbertCentrality
import ACSP.AlbertStrong
import ACSP.AlbertRationalPlane

/-! # Theorem B for the Albert group over the rational field -/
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
theorem albert_rational [Subsingleton (F →+* ℝ)]
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (ch : (Counting.byNorm F).Chebotarev FiniteIdeles.frobeniusAt)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      RationalPlaneForms d ch r ((positive_of_one_place ξ).model hd ξ))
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
      (FiniteIdeles.primes_arithmetic ch) hd) Λ cp
  exact inv.order_two cp size

end
end ACSP.Arithmetic
