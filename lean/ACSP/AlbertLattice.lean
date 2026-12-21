import ACSP.RamifiedPlane
import ACSP.AlbertRestriction
import ACSP.CentralAfterInverting
import ACSP.MeasurableTransgression
import ACSP.PlaneDivision
import ACSP.AlbertDiagonal
import ACSP.NormalForms
import ACSP.Transgression
import ACSP.AlbertAssembly
import ACSP.OddColumns
import ACSP.PlaneModels

/-!
# Conditional Theorem B for the Albert group

The rational points and the two local matrix calculations supply
the varying quaternionic planes. The doubling coordinates are constructed from the trace pairing.
The same split place detects the reflection and supplies the rotation.
The arithmetic hypotheses on each plane are those of the odd ramification theorem in dimension three.
-/
namespace ACSP.Cayley.Double
open Hermitian Detection Topology Arithmetic Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] Composition.Subplane.ring
open scoped Matrix commutatorElement Matrix.Norms.Elementwise
noncomputable section

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {K D O : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [Ring D] [StarRing D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D]
    [NoZeroDivisors D] [T2Space D] [ContinuousStar D] [ContinuousSMul K D] [FiniteDimensional K D]
    [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    (B : QuaternionModel K D) (C : Coordinates K D O) {b : Kˣ} {N : Composition K O}
    [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O]
    {T : ScalarStar K O} {σ : F →+* K} (e : Composition.Extension M N σ)
    {A : Type} [Group A] [TopologicalSpace A]
local notation "Γ" => automorphisms (weights d) S
local notation "G" => automorphisms (weights b) T
local notation "J" => space (weights b) T
local notation "I" => Composition.Subplane M σ

variable {L X : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [NormedEntries X] [Nontrivial X] [NormedSpace L X] [StarRing X] [FiniteDimensional L X]
    [IsScalarTower L X X] [SMulCommClass L X X]
    {c : Lˣ} {Y : ScalarStar L X} {N' : Composition L X} {τ : F →+* L}
    (f : Composition.Extension M N' τ)
local notation "U" => automorphisms (weights c) Y

set_option maxHeartbeats 1350000 in
include B C e f in
theorem albert_lattice
    [TopologicalSpace G] [TopologicalSpace U] [IsTopologicalGroup U]
    (top : IsInducing (fun g : G => fun y : J => (g.val y).val))
    (tv : IsInducing (fun g : U => fun y : space (weights c) Y => (g.val y).val))
    (cr : Continuous N.re) (cn : Continuous N.norm)
    (r : Factor G A) (ci : Continuous r.incl) (cp : Continuous r.proj)
    (v : Factor U A) (vi : Continuous v.incl) (vp : Continuous v.proj)
    (ρ : Γ →* A) (dense : DenseRange ρ)
    (dim : Module.finrank F V = 8) (localDim : Module.finrank L X = 8) (nd : M.Nondegenerate)
    (db : σ (d:F) = (b:K)) (dc : τ (d:F) = (c:L))
    (atR : r.proj.comp ρ = e.automorphism S T db (dim.trans (C.dimension B).symm) nd)
    (atV : v.proj.comp ρ = f.automorphism S Y dc (dim.trans localDim.symm) nd)
    {E : I → Type} [∀ P, Group (E P)]
    (q : ∀ P : I, isometries (gram (D := P.algebra) (d : F)) →* E P)
    (η : ∀ P, E P →* A)
    (l : ∀ P : I, Factor (isometries (gram (D := P.extended f) (c:L))) (E P))
    (fac : ∀ P y, η P ((l P).incl y) =
      v.incl ((P.models f dim localDim nd).localModel.subgroup (P.toPair.extend f).model c Y y))
    (entries : ∀ P x i j, ((l P).proj (q P x)).val.val i j = P.toPair.extendMap f (x.val.val i j))
    {r₀ : L} (square : r₀^2 = -(c:L))
    (roots : ∀ α : Lˣ →* U, (∀ u, IsRotation c (circle square u) (α u)) →
      Nonempty (RootGroups α))
    (perfect : Group.IsPerfect Γ) (normalV : CentralOrFull U)
    [IsTopologicalGroup A] [T2Space A]
    [TotallyDisconnectedSpace A] [SecondCountableTopology A]
    [∀ P, TopologicalSpace (E P)] [∀ P, IsTopologicalGroup (E P)]
    [∀ P, T2Space (E P)] [∀ P, TotallyDisconnectedSpace (E P)]
    {Λ : OpenSubgroup A} {Λ' : ∀ P, OpenSubgroup (E P)}
    (compact : IsCompact (Λ : Set A)) (cv : ∀ P, IsCompact (Λ' P : Set (E P)))
    (dq : ∀ P, DenseRange (q P))
    (ct : ∀ P, Continuous (η P))
    (diag : ∀ P x, ρ ((P.models f dim localDim nd).rational.subgroup P.toPair.model d S x) = η P (q P x))
    (levels : ∀ P, ∀ g ∈ Λ' P, η P g ∈ Λ)
    (central : CentralModulo ρ v.incl.range)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (positive : ∀ ξ : F →+* ℝ, ∀ z, M.norm z ≠ 0 → 0 < ξ (M.norm z))
    (norm : ∀ P : I, P.toPair.model.NormTheorem)
    {Z' : I → Type} [∀ P, Group (Z' P)] [∀ P, TopologicalSpace (Z' P)]
    {p₀ : ℕ} (prime : p₀.Prime) (odd : Odd p₀) (small : ‖(p₀:K)‖ < 1)
    (input : ∀ P : I, AdelicHypotheses (P.ramified prime odd small)
      ((q P).comp (columnEquiv P.toPair.model d).toMonoidHom) (Λ' P) (Z' P)) :
    ∃ κ : (p ρ Λ).ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : GroupOf ρ Λ) x, κ (g • x) = κ x) ∧
      ∃ j : Ab (congruence ρ Λ compact).ker ≃ₜ+ ZMod 2,
        ∀ x : (congruence ρ Λ compact).ker,
          j (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ Λ compact x)).toAdd := by
  let ram := fun P : I => P.ramified prime odd small
  refine albert_of_planes B C e f top tv cr cn r ci cp v vi vp ρ dense dim localDim nd db dc
    atR atV q η l fac entries square roots perfect normalV compact cv dq ct diag levels central size ?_
  intro P
  have localNormal := P.completion.plane_normal d (norm P) prime odd small
  have : Group.IsPerfect ((ram P).group (rowWeights d)) :=
    ((ram P).model.isometry_normal _ localNormal).1
  have : IsSimpleGroup ((ram P).group (rowWeights d) ⧸
      Subgroup.center ((ram P).group (rowWeights d))) :=
    ((ram P).model.isometry_normal _ localNormal).2
  have : CharZero P.algebra :=
    (RingHom.charZero_iff (algebraMap F P.algebra).injective).mp inferInstance
  exact (input P).vanish (cv P) (change_dense (q P) (columnEquiv P.toPair.model d) (dq P))
    rfl rfl (P.definite positive) (norm P)

end
end ACSP.Cayley.Double
