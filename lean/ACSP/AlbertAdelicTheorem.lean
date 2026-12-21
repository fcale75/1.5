import ACSP.AlbertRestricted
import ACSP.AlbertRationalModel

/-! # Type F₄ with the adelic map given by extension of scalars -/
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
local notation "ρ" => diagonal T nd b
local notation "H" => LocalGroups.H (groups T nd b)


variable {D : Type}
    [Ring D] [StarRing D] [Algebra (w.adicCompletion F) D] [TopologicalSpace D] [IsTopologicalRing D]
    [NoZeroDivisors D] [T2Space D] [ContinuousStar D] [ContinuousSMul (w.adicCompletion F) D]
    [FiniteDimensional (w.adicCompletion F) D]
    (B : QuaternionModel (w.adicCompletion F) D)
    (C : Coordinates (w.adicCompletion F) D (T w).O)

variable
    (dim : finrank F V = 8)
    (dense : DenseRange (diagonal T nd b))
    {r : z.adicCompletion F} (square : r^2 = -algebraMap F (z.adicCompletion F) d.val)
    (perfect : Group.IsPerfect (automorphisms (weights d) S)) (normalV : CentralOrFull ((T z).points d))
    (higher : CentralAway (diagonal T nd b) z)
include B C dim dense square perfect normalV higher

set_option maxHeartbeats 2700000 in
theorem albert_adelic_invariance
    (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (positive : ∀ ν : F →+* ℝ, ∀ x, M.norm x ≠ 0 → 0 < ν (M.norm x))
    {ξ : F →+* ℝ} (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (norms : PositiveNorms F)
    (input : ∀ P : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
      OddPlaneInput d ξ (P.odd_at odd) (norms.model (P.definite positive) ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    PrimeInvariance ρ Λ := by
  exact albert_product_invariance (L := groups T nd b) (w := w) (z := z)
      (b := weight d w) (c := weight d z) (T := (T w).starLaw) (Y := (T z).starLaw)
      B C (T w).e (T z).e LocalAlbert.induced LocalAlbert.induced
      (T w).N.re_continuous (T w).N.norm_continuous
      (identify T nd b w) (identify T nd b z) ρ dense dim ((T z).dim.symm.trans dim) nd
      (weight_val d w) (weight_val d z) rfl rfl (coordinates T nd b)
      square perfect normalV cp ⟨((groups T nd b).factor z).normal,higher⟩ odd positive neg other norms input

set_option maxHeartbeats 2700000 in
theorem albert_adelic
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (positive : ∀ ν : F →+* ℝ, ∀ x, M.norm x ≠ 0 → 0 < ν (M.norm x))
    {ξ : F →+* ℝ} (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (norms : PositiveNorms F)
    (R : FiniteIdeles.FrobeniusPlaces F) (ar : R.arithmetic) (cft : FiniteIdeles.ClassFieldTheory R)
    (input : ∀ P : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
      AlbertPlaneForms d ξ (P.odd_at odd) (norms.model (P.definite positive) ξ) R cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  have := (coordinates T nd b).second Λ cp
  exact (albert_adelic_invariance T nd b B C dim dense square perfect normalV higher
    odd positive neg other norms (fun P => (input P).plane ar (P.definite positive)) Λ cp).order_two cp size

end Fiber
end
end ACSP.Cayley.Double
