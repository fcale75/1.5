import ACSP.AlbertWeights
import ACSP.AlbertPlaneForms
import ACSP.AlbertAdelic
import ACSP.AlbertLocalCoordinates

/-!
# The Albert case with the restricted product of local groups
-/
namespace ACSP.Cayley.Double
open NumberField IsDedekindDomain Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Hermitian Detection Topology Arithmetic Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] Composition.Subplane.ring
open scoped Matrix commutatorElement Matrix.Norms.Elementwise
noncomputable section

variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {w z : HeightOneSpectrum (𝓞 F)}
variable {D O : Type}
    [Ring D] [StarRing D] [Algebra (w.adicCompletion F) D] [TopologicalSpace D] [IsTopologicalRing D]
    [NoZeroDivisors D] [T2Space D] [ContinuousStar D] [ContinuousSMul (w.adicCompletion F) D] [FiniteDimensional (w.adicCompletion F) D]
    [NonAssocRing O] [Module (w.adicCompletion F) O] [StarRing O]
    [IsScalarTower (w.adicCompletion F) O O] [SMulCommClass (w.adicCompletion F) O O] [Nontrivial O]
    (B : QuaternionModel (w.adicCompletion F) D) (C : Coordinates (w.adicCompletion F) D O) {b : (w.adicCompletion F)ˣ} {N : Composition (w.adicCompletion F) O}
    [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul (w.adicCompletion F) O]
    {T : ScalarStar (w.adicCompletion F) O} (e : Composition.Extension M N (algebraMap F (w.adicCompletion F)))
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "A" => LocalGroups.H L
local notation "Γ" => automorphisms (weights d) S
local notation "G" => automorphisms (weights b) T
local notation "J" => space (weights b) T
local notation "I" => Composition.Subplane M (algebraMap F (w.adicCompletion F))

variable {X : Type}
    [NormedEntries X] [Nontrivial X] [NormedSpace (z.adicCompletion F) X] [StarRing X] [FiniteDimensional (z.adicCompletion F) X]
    [IsScalarTower (z.adicCompletion F) X X] [SMulCommClass (z.adicCompletion F) X X]
    {c : (z.adicCompletion F)ˣ} {Y : ScalarStar (z.adicCompletion F) X} {N' : Composition (z.adicCompletion F) X}
    (f : Composition.Extension M N' (algebraMap F (z.adicCompletion F)))
local notation "U" => automorphisms (weights c) Y

variable
    [TopologicalSpace (automorphisms (weights b) T)] [TopologicalSpace (automorphisms (weights c) Y)] [IsTopologicalGroup (automorphisms (weights c) Y)]
    (top : IsInducing (fun g : (automorphisms (weights b) T) => fun y : (space (weights b) T) => (g.val y).val))
    (tv : IsInducing (fun g : (automorphisms (weights c) Y) => fun y : space (weights c) Y => (g.val y).val))
    (cr : Continuous N.re) (cn : Continuous N.norm)
    (r : L.G w ≃ₜ* (automorphisms (weights b) T)) (v : L.G z ≃ₜ* (automorphisms (weights c) Y))
    (ρ : (automorphisms (weights d) S) →* (LocalGroups.H L)) (dense : DenseRange ρ)
    (dim : Module.finrank F V = 8) (localDim : Module.finrank (z.adicCompletion F) X = 8) (nd : M.Nondegenerate)
    (db : (algebraMap F (w.adicCompletion F)) (d:F) = (b:(w.adicCompletion F))) (dc : algebraMap F (z.adicCompletion F) (d:F) = (c:(z.adicCompletion F)))
    (atR : ((L.factor w).identify r.toMulEquiv).proj.comp ρ = e.automorphism S T db (dim.trans (C.dimension B).symm) nd)
    (atV : ((L.factor z).identify v.toMulEquiv).proj.comp ρ = f.automorphism S Y dc (dim.trans localDim.symm) nd)
    (E : LocalCoordinates (L := L) (d := d) (S := S) ρ)
    {r₀ : (z.adicCompletion F)} (square : r₀^2 = -(c:(z.adicCompletion F)))
    (perfect : Group.IsPerfect (automorphisms (weights d) S)) (normalV : CentralOrFull (automorphisms (weights c) Y))
    {Λ : OpenSubgroup (LocalGroups.H L)} (compact : IsCompact (Λ : Set (LocalGroups.H L)))
    (central : CentralModulo ρ ((L.factor z).identify v.toMulEquiv).incl.range)
include B C e f top tv cr cn r v ρ dense dim localDim nd db dc atR atV E square perfect normalV compact central

set_option maxHeartbeats 2900000 in
theorem albert_product_invariance
    (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (positive : ∀ ν : F →+* ℝ, ∀ z, M.norm z ≠ 0 → 0 < ν (M.norm z))
    {ξ : F →+* ℝ} (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (norms : PositiveNorms F)
    (input : ∀ P : I,
      OddPlaneInput d ξ (P.odd_at odd) (norms.model (P.definite positive) ξ)) :
    PrimeInvariance ρ Λ := by
  exact albert_coordinates_invariance B C e f top tv cr cn
    ((L.factor w).identify r.toMulEquiv)
    ((L.inclusion w).comp r.symm.continuous) (r.continuous.comp (L.projection w))
    ((L.factor z).identify v.toMulEquiv)
    ((L.inclusion z).comp v.symm.continuous) (v.continuous.comp (L.projection z))
    ρ dense dim localDim nd db dc atR atV E.adelic (E.supported z v.toMulEquiv)
    square (rotation_curves square tv normalV) perfect normalV compact central odd positive neg other norms
    input

set_option maxHeartbeats 2900000 in
theorem albert_product
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (positive : ∀ ν : F →+* ℝ, ∀ z, M.norm z ≠ 0 → 0 < ν (M.norm z))
    {ξ : F →+* ℝ} (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (norms : PositiveNorms F)
    (R : FiniteIdeles.FrobeniusPlaces F) (ar : R.arithmetic) (cft : FiniteIdeles.ClassFieldTheory R)
    (input : ∀ P : I,
      AlbertPlaneForms d ξ (P.odd_at odd) (norms.model (P.definite positive) ξ) R cft) :
    ∃ κ : (p ρ Λ).ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : GroupOf ρ Λ) x, κ (g • x) = κ x) ∧
      ∃ j : Ab (congruence ρ Λ compact).ker ≃ₜ+ ZMod 2,
        ∀ x : (congruence ρ Λ compact).ker,
          j (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ Λ compact x)).toAdd := by
  have := E.second Λ compact
  exact (albert_product_invariance B C e f top tv cr cn r v ρ dense dim localDim nd db dc atR atV E square perfect normalV compact central
    odd positive neg other norms (fun P => (input P).plane ar (P.definite positive))).sign compact size

end
end ACSP.Cayley.Double
