import ACSP.ArithmeticPrimes
import ACSP.AlbertTheorem
import ACSP.AlbertScalarExtension

/-! # Theorem B for the Albert group of a totally definite octonion algebra -/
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
include M in
omit [NumberField F] [IsTotallyReal F] [IsScalarTower F V V] [SMulCommClass F V V]
    [Nontrivial V] [FiniteDimensional F V] in
theorem albert_scalar : ScalarStar F V := M.scalar
local notation "S" => albert_scalar M
local notation "Γ" => automorphisms (weights d) S
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b
local notation "H" => LocalGroups.H (Fiber.groups T reg b)

set_option maxHeartbeats 2500000 in
theorem albert_b
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (dense : DenseRange ρ)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, InvertedAt ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (norms : PositiveNorms F)
    (ch : (Counting.byNorm F).Chebotarev FiniteIdeles.frobeniusAt)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.primes ch))
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r (norms.model hd ξ) (FiniteIdeles.primes ch) cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  exact Fiber.albert T b ξ pos dim neg other dense localNormal higher size
    norms (FiniteIdeles.primes ch) (FiniteIdeles.primes_arithmetic ch) cft forms Λ cp

end
end ACSP.Arithmetic
