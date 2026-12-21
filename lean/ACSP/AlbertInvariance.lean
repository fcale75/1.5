import ACSP.OddCuspidal
import ACSP.LocalDichotomy
import ACSP.SurfaceBinary

/-! # Centrality and the local bounds for the Albert group

For finiteness, it suffices to know finiteness of the local second
cohomology at a single place. No global metaplectic order is assumed.
-/
namespace ACSP.Arithmetic
open Topology Filter Kernel NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F R : Type} [Field F] [NumberField F] [Group R]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
variable {N : LocalGroups (HeightOneSpectrum (𝓞 F))} {δ : R →* N.H} {V : OpenSubgroup N.H}

structure LocalOrders (δ : R →* N.H) (V : OpenSubgroup N.H) (cp : IsCompact (V : Set N.H)) : Prop where
  invariant : PrimeInvariance δ V
  central : ∀ (g : GroupOf δ V) (x : (p δ V).ker), q _ (g • x) = q _ x
  global_bound : Nat.card (Ab (congruence δ V cp).ker) ∣ Nat.card (MeasurableMeta δ)
  global_dichotomy : Nat.card (MeasurableMeta δ) ∣ 2 → AbelianDichotomy δ (congruence δ V cp).ker
  divides : ∀ v, Nat.card (Ab (congruence δ V cp).ker) ∣ Nat.card (LocalH2 (N.G v))
  finite : (∃ v, Finite (LocalH2 (N.G v))) → Finite (Ab (congruence δ V cp).ker)
  dichotomy_at : ∀ v, Nat.card (LocalH2 (N.G v)) ∣ 2 → AbelianDichotomy δ (congruence δ V cp).ker
  dichotomy : (∀ᶠ v : Pl in cofinite, FiniteIsometries.AtOdd.degreeOne v →
    Nat.card (LocalH2 (N.G v)) ∣ v.asIdeal.absNorm - 1) → AbelianDichotomy δ (congruence δ V cp).ker

theorem PrimeInvariance.local_orders [IsTotallyReal F] [SecondCountableTopology N.H]
    (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    (normal : ∀ v, CentralOrFull (N.G v)) (higher : ∀ v, InvertedAt δ v) :
    LocalOrders (F := F) (N := N) δ V cp := by
  refine ⟨h,h.central cp,h.dvd_metaplectic cp,h.dichotomy_of_metaplectic cp,
    fun v => h.dvd_at cp (normal v) (higher v),?_,
    fun v => h.dichotomy_at cp (normal v) (higher v),h.dichotomy_of_local_orders (F := F) (A := N) cp normal higher⟩
  rintro ⟨v,fin⟩
  exact h.finite_at cp (normal v) (higher v) fin

end
end ACSP.Arithmetic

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

structure AlbertCuspidal (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  higher : ∀ v, CentralAway δ v
  surfaces : PlaneVanishing B.a σ
  attachments : PlaneCoordinates.OddCuspidal r.model
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s)

variable {d σ}

theorem AlbertCuspidal.plane {r : RamifiedPrime B} {norm : B.NormTheorem}
    (h : AlbertCuspidal d σ r norm) : OddPlaneInput d σ r norm :=
  ⟨h.higher,h.surfaces,_,h.attachments.forms⟩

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
theorem albert_cuspidal_local
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (dense : DenseRange ρ)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, InvertedAt ρ z)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertCuspidal d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    LocalOrders (F := F) (N := Fiber.groups T reg b) ρ Λ cp := by
  have := (Fiber.coordinates T reg b).second Λ cp
  have h := Fiber.albert_from_planes T b ξ pos dim neg other dense localNormal higher
    (QuadraticForms.reduced_norm F) (fun hd r => (forms hd r).plane) Λ cp
  exact h.local_orders (F := F) (N := Fiber.groups T reg b) cp localNormal higher

set_option maxHeartbeats 2500000 in
theorem albert_cuspidal
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (dense : DenseRange ρ)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, InvertedAt ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertCuspidal d ξ r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have := (Fiber.coordinates T reg b).second Λ cp
  exact (albert_cuspidal_local M d ξ pos dim neg other dense localNormal higher forms Λ cp).invariant.order_two cp size

set_option maxHeartbeats 2500000 in
theorem albert_local
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (dense : DenseRange ρ)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, InvertedAt ρ z)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r ((QuadraticForms.reduced_norm F).model hd ξ) (FiniteIdeles.arithmeticPrimes F) cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    LocalOrders (F := F) (N := Fiber.groups T reg b) ρ Λ cp := by
  have := (Fiber.coordinates T reg b).second Λ cp
  have h := Fiber.albert_invariance T b ξ pos dim neg other dense localNormal higher
    (QuadraticForms.reduced_norm F) (FiniteIdeles.arithmeticPrimes F)
    (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions)
    cft forms Λ cp
  exact h.local_orders (F := F) (N := Fiber.groups T reg b) cp localNormal higher

set_option maxHeartbeats 2500000 in
theorem albert_rational_local [Subsingleton (F →+* ℝ)]
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0)
    (dense : DenseRange ρ)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, InvertedAt ρ z)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r ((positive_of_one_place ξ).model hd ξ) (FiniteIdeles.arithmeticPrimes F)
        (FiniteIdeles.RationalPlace.reciprocity _
          (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions)))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    LocalOrders (F := F) (N := Fiber.groups T reg b) ρ Λ cp := by
  have other (ν : F →+* ℝ) (ne : ν ≠ ξ) : 0 < ν d.val := (ne (Subsingleton.elim _ _)).elim
  have := (Fiber.coordinates T reg b).second Λ cp
  have h := Fiber.albert_invariance T b ξ pos dim neg other dense localNormal higher
    (positive_of_one_place ξ) (FiniteIdeles.arithmeticPrimes F)
    (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions)
    (FiniteIdeles.RationalPlace.reciprocity _
      (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions)) forms Λ cp
  exact h.local_orders (F := F) (N := Fiber.groups T reg b) cp localNormal higher

end
end ACSP.Arithmetic
