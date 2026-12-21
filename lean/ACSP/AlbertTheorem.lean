import ACSP.AlbertDivision
import ACSP.AlbertAdelicTheorem
import ACSP.AlbertPerfect

/-! # Theorem B for the Albert matrix model with totally definite octonion norm -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I

open Detection Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] Composition.Subplane.ring

variable [IsTotallyReal F] {w z : HeightOneSpectrum (𝓞 F)}

open Hermitian.QuaternionModel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation


open scoped Quaternion
private theorem quaternion_scalar {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (a b : L) : ContinuousSMul L ℍ[L,a,b] := inferInstance

variable (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

include ξ pos in
omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    [NumberField F] [IsTotallyReal F] in
theorem anisotropic (x : V) (nx : x ≠ 0) : M.norm x ≠ 0 := by
  intro eq
  have lt := pos ξ x nx
  rw [eq,map_zero] at lt
  exact lt_irrefl _ lt

include pos in
omit [IsScalarTower F V V] [SMulCommClass F V V] [FiniteDimensional F V]
    [NumberField F] [IsTotallyReal F] in
theorem positive_norm (ν : F →+* ℝ) (x : V) (nx : M.norm x ≠ 0) : 0 < ν (M.norm x) := by
  apply pos ν x
  rintro rfl
  apply nx
  have h := M.norm_eq 0
  rw [zero_mul,eq_comm,smul_eq_zero] at h
  exact h.resolve_right one_ne_zero

local notation "reg" => Composition.trace_regular (anisotropic ξ pos)
local notation "ρ" => diagonal T reg b
local notation "H" => LocalGroups.H (groups T reg b)

variable
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (dense : DenseRange (diagonal T (Composition.trace_regular (anisotropic ξ pos)) b))
    (localNormal : ∀ z : (HeightOneSpectrum (𝓞 F)), CentralOrFull ((T z).points d))
include dim neg other dense localNormal

set_option maxHeartbeats 2500000 in
theorem albert_from_centrality
    (perfect : Group.IsPerfect Γ)
    (central : ∀ z : Pl, CentralAway ρ z)
    (norms : PositiveNorms F)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      OddPlaneInput d ξ r (norms.model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    PrimeInvariance ρ Λ := by
  obtain ⟨w,z,_,odd,⟨r,square⟩,P,div,⟨W⟩⟩ := auxiliary T d dim (anisotropic ξ pos)
  have : ContinuousSMul (w.adicCompletion F) ℍ[w.adicCompletion F,P.a,P.b] :=
    quaternion_scalar P.a P.b
  exact albert_adelic_invariance T reg b P.model W dim dense square perfect (localNormal z) (central z)
    odd (positive_norm pos) neg other norms
    (fun A => forms (A.definite (positive_norm pos)) (A.odd_at odd)) Λ cp

variable
    (higher : ∀ z : (HeightOneSpectrum (𝓞 F)), InvertedAt (diagonal T (Composition.trace_regular (anisotropic ξ pos)) b) z)
include higher

set_option maxHeartbeats 2500000 in
theorem albert_from_planes
    (norms : PositiveNorms F)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      OddPlaneInput d ξ r (norms.model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    PrimeInvariance ρ Λ := by
  obtain ⟨w,_⟩ := auxiliary T d dim (anisotropic ξ pos)
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨w⟩
  have perfect := albert_perfect M ξ pos dim norms neg other dense higher
  exact albert_from_centrality T b ξ pos dim neg other dense localNormal perfect
    (fun z => (higher z).centralAway) norms forms Λ cp

set_option maxHeartbeats 2500000 in
theorem albert_invariance
    (norms : PositiveNorms F)
    (R : FiniteIdeles.FrobeniusPlaces F) (ar : R.arithmetic) (cft : FiniteIdeles.ClassFieldTheory R)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r (norms.model hd ξ) R cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    PrimeInvariance ρ Λ := by
  exact albert_from_planes T b ξ pos dim neg other dense localNormal higher norms
    (fun hd r => (forms hd r).plane ar hd) Λ cp

set_option maxHeartbeats 2500000 in
theorem albert
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (norms : PositiveNorms F)
    (R : FiniteIdeles.FrobeniusPlaces F) (ar : R.arithmetic) (cft : FiniteIdeles.ClassFieldTheory R)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r (norms.model hd ξ) R cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have := (coordinates T reg b).second Λ cp
  exact (albert_invariance T b ξ pos dim neg other dense localNormal higher
    norms R ar cft forms Λ cp).order_two cp size

end Fiber
end
end ACSP.Cayley.Double
