import ACSP.AlbertRestriction
import ACSP.AlbertPlaneCharacters

/-!
# Type F₄ using the odd ramification theorem on the selected planes

The plane groups, their rational maps and their compact open levels
are constructed here. The only cohomology input is the same surface
and eigenform input as for the quaternionic case.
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
    {w : HeightOneSpectrum (𝓞 F)}
variable {D O : Type}
    [Ring D] [StarRing D] [Algebra (w.adicCompletion F) D] [TopologicalSpace D] [IsTopologicalRing D]
    [NoZeroDivisors D] [T2Space D] [ContinuousStar D] [ContinuousSMul (w.adicCompletion F) D] [FiniteDimensional (w.adicCompletion F) D]
    [NonAssocRing O] [Module (w.adicCompletion F) O] [StarRing O]
    [IsScalarTower (w.adicCompletion F) O O] [SMulCommClass (w.adicCompletion F) O O] [Nontrivial O]
    (B : QuaternionModel (w.adicCompletion F) D) (C : Coordinates (w.adicCompletion F) D O) {b : (w.adicCompletion F)ˣ} {N : Composition (w.adicCompletion F) O}
    [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul (w.adicCompletion F) O]
    {T : ScalarStar (w.adicCompletion F) O} (e : Composition.Extension M N (algebraMap F (w.adicCompletion F)))
    {A : Type} [Group A] [TopologicalSpace A]
local notation "Γ" => automorphisms (weights d) S
local notation "G" => automorphisms (weights b) T
local notation "J" => space (weights b) T
local notation "I" => Composition.Subplane M (algebraMap F (w.adicCompletion F))

variable {L X : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [NormedEntries X] [Nontrivial X] [NormedSpace L X] [StarRing X] [FiniteDimensional L X]
    [IsScalarTower L X X] [SMulCommClass L X X]
    {c : Lˣ} {Y : ScalarStar L X} {N' : Composition L X} {τ : F →+* L}
    (f : Composition.Extension M N' τ)
local notation "U" => automorphisms (weights c) Y

variable
    [TopologicalSpace (automorphisms (weights b) T)] [TopologicalSpace (automorphisms (weights c) Y)] [IsTopologicalGroup (automorphisms (weights c) Y)]
    (top : IsInducing (fun g : (automorphisms (weights b) T) => fun y : (space (weights b) T) => (g.val y).val))
    (tv : IsInducing (fun g : (automorphisms (weights c) Y) => fun y : space (weights c) Y => (g.val y).val))
    (cr : Continuous N.re) (cn : Continuous N.norm)
    (r : Factor (automorphisms (weights b) T) A) (ci : Continuous r.incl) (cp : Continuous r.proj)
    (v : Factor (automorphisms (weights c) Y) A) (vi : Continuous v.incl) (vp : Continuous v.proj)
    (ρ : (automorphisms (weights d) S) →* A) (dense : DenseRange ρ)
    (dim : Module.finrank F V = 8) (localDim : Module.finrank L X = 8) (nd : M.Nondegenerate)
    (db : (algebraMap F (w.adicCompletion F)) (d:F) = (b:(w.adicCompletion F))) (dc : τ (d:F) = (c:L))
    (atR : r.proj.comp ρ = e.automorphism S T db (dim.trans (C.dimension B).symm) nd)
    (atV : v.proj.comp ρ = f.automorphism S Y dc (dim.trans localDim.symm) nd)
    (η : ∀ P : (Composition.Subplane M (algebraMap F (w.adicCompletion F))), (P.finiteGroups d).H →* A)
    (l : ∀ P : (Composition.Subplane M (algebraMap F (w.adicCompletion F))), Factor (isometries (gram (D := P.extended f) (c:L))) (P.finiteGroups d).H)
    (fac : ∀ (P : (Composition.Subplane M (algebraMap F (w.adicCompletion F)))) y, η P ((l P).incl y) =
      v.incl ((P.models f dim localDim nd).localModel.subgroup (P.toPair.extend f).model c Y y))
    (entries : ∀ (P : (Composition.Subplane M (algebraMap F (w.adicCompletion F)))) x i j, ((l P).proj (P.columns d x)).val.val i j = P.toPair.extendMap f (x.val.val i j))
    {r₀ : L} (square : r₀^2 = -(c:L))
    (roots : ∀ α : Lˣ →* (automorphisms (weights c) Y), (∀ u, IsRotation c (circle square u) (α u)) →
      Nonempty (RootGroups α))
    (perfect : Group.IsPerfect (automorphisms (weights d) S)) (normalV : CentralOrFull (automorphisms (weights c) Y))
    [IsTopologicalGroup A] [T2Space A]
    [TotallyDisconnectedSpace A] [SecondCountableTopology A]
    {Λ : OpenSubgroup A} (compact : IsCompact (Λ : Set A))
    (ct : ∀ P : (Composition.Subplane M (algebraMap F (w.adicCompletion F))), Continuous (η P))
    (diag : ∀ (P : (Composition.Subplane M (algebraMap F (w.adicCompletion F)))) x, ρ ((P.models f dim localDim nd).rational.subgroup P.toPair.model d S x) = η P (P.columns d x))
    (central : CentralModulo ρ v.incl.range)
include B C e f top tv cr cn r ci cp v vi vp ρ dense dim localDim nd db dc atR atV η l fac entries square roots perfect normalV compact ct diag central

set_option maxHeartbeats 2900000 in
omit [SecondCountableTopology A] in
theorem albert_arithmetic_invariance
    (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (positive : ∀ ν : F →+* ℝ, ∀ z, M.norm z ≠ 0 → 0 < ν (M.norm z))
    {ξ : F →+* ℝ} (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (norms : PositiveNorms F)
    (input : ∀ P : I, OddPlaneInput d ξ (P.odd_at odd) (norms.model (P.definite positive) ξ)) :
    PrimeInvariance ρ Λ := by
  choose W cw levels using fun P : I => (P.finiteGroups d).level_under (η P) (ct P) Λ
  have planes := fun P : I => P.plane_characters d odd (P.definite positive) neg other
    (input P) (W P) (cw P)
  exact albert_of_planes_invariance (K := w.adicCompletion F) (σ := algebraMap F (w.adicCompletion F)) B C e f top tv cr cn r ci cp v vi vp ρ dense dim localDim nd db dc
    atR atV (E := fun P : I => (P.finiteGroups d).H) (fun P => P.columns d) η l fac entries
    square roots perfect normalV compact cw (fun P => (planes P).1) ct diag levels central
    (fun P => (planes P).2)

set_option maxHeartbeats 2900000 in
theorem albert_arithmetic
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (positive : ∀ ν : F →+* ℝ, ∀ z, M.norm z ≠ 0 → 0 < ν (M.norm z))
    {ξ : F →+* ℝ} (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (norms : PositiveNorms F)
    (input : ∀ P : I, OddPlaneInput d ξ (P.odd_at odd) (norms.model (P.definite positive) ξ)) :
    ∃ κ : (p ρ Λ).ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : GroupOf ρ Λ) x, κ (g • x) = κ x) ∧
      ∃ j : Ab (congruence ρ Λ compact).ker ≃ₜ+ ZMod 2,
        ∀ x : (congruence ρ Λ compact).ker,
          j (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ Λ compact x)).toAdd := by
  exact (albert_arithmetic_invariance B C e f top tv cr cn r ci cp v vi vp ρ dense dim localDim nd db dc atR atV η l fac entries square roots perfect normalV compact ct diag central
    odd positive neg other norms input).sign compact size

end
end ACSP.Cayley.Double
