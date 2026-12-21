import ACSP.CharacterTransfer
import ACSP.PlanePerfect
import ACSP.CentralStabilizer
import ACSP.MeasurableTransgression
import ACSP.PlaneDivision
import ACSP.AlbertDiagonal
import ACSP.Transgression
import ACSP.AlbertAssembly
import ACSP.CayleyCompletion
import ACSP.PlaneRows
import ACSP.PlaneModels

/-!
# Conditional Theorem B for the Albert group

The rational points and the two local matrix calculations supply
the varying quaternionic planes. The doubling coordinates are constructed from the trace pairing.
The same split place detects the reflection and supplies the rotation.
Only invariance of the characters of the congruence kernels of the planes is needed.
-/
namespace ACSP.Cayley.Double
open Hermitian Detection Topology Arithmetic Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] Composition.Subplane.ring
open scoped Matrix commutatorElement Matrix.Norms.Elementwise
noncomputable section

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {K D O : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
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

private theorem complete_normed (L E : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E] : CompleteSpace E :=
  FiniteDimensional.complete L E

variable
    [TopologicalSpace (automorphisms (weights b) T)] [TopologicalSpace (automorphisms (weights c) Y)] [IsTopologicalGroup (automorphisms (weights c) Y)]
    (top : IsInducing (fun g : (automorphisms (weights b) T) => fun y : (space (weights b) T) => (g.val y).val))
    (tv : IsInducing (fun g : (automorphisms (weights c) Y) => fun y : space (weights c) Y => (g.val y).val))
    (cr : Continuous N.re) (cn : Continuous N.norm)
    (r : Factor (automorphisms (weights b) T) A) (ci : Continuous r.incl) (cp : Continuous r.proj)
    (v : Factor (automorphisms (weights c) Y) A) (vi : Continuous v.incl) (vp : Continuous v.proj)
    (ρ : (automorphisms (weights d) S) →* A) (dense : DenseRange ρ)
    (dim : Module.finrank F V = 8) (localDim : Module.finrank L X = 8) (nd : M.Nondegenerate)
    (db : σ (d:F) = (b:K)) (dc : τ (d:F) = (c:L))
    (atR : r.proj.comp ρ = e.automorphism S T db (dim.trans (C.dimension B).symm) nd)
    (atV : v.proj.comp ρ = f.automorphism S Y dc (dim.trans localDim.symm) nd)
    {E : (Composition.Subplane M σ) → Type} [∀ P, Group (E P)]
    (q : ∀ P : (Composition.Subplane M σ), isometries (gram (D := P.algebra) (d : F)) →* E P)
    (η : ∀ P, E P →* A)
    (l : ∀ P : (Composition.Subplane M σ), Factor (isometries (gram (D := P.extended f) (c:L))) (E P))
    (fac : ∀ P y, η P ((l P).incl y) =
      v.incl ((P.models f dim localDim nd).localModel.subgroup (P.toPair.extend f).model c Y y))
    (entries : ∀ P x i j, ((l P).proj (q P x)).val.val i j = P.toPair.extendMap f (x.val.val i j))
    {r₀ : L} (square : r₀^2 = -(c:L))
    (roots : ∀ α : Lˣ →* (automorphisms (weights c) Y), (∀ u, IsRotation c (circle square u) (α u)) →
      Nonempty (RootGroups α))
    (perfect : Group.IsPerfect (automorphisms (weights d) S)) (normalV : CentralOrFull (automorphisms (weights c) Y))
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
include B C e f top tv cr cn r ci cp v vi vp ρ dense dim localDim nd db dc atR atV q η l fac entries square roots perfect normalV compact cv dq ct diag levels central

set_option maxHeartbeats 1350000 in
omit [SecondCountableTopology A] in
theorem albert_of_planes_invariance
    (plane : ∀ P : I, ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
        invariantCharacters ((q P).comp (columnEquiv P.toPair.model d).toMonoidHom) (Λ' P) k) :
    PrimeInvariance ρ Λ := by
  let s := reflection d S
  have hs : IsAxis s := reflection_axis d S
  have hv := f.diagonal_axis S Y dc (dim.trans localDim.symm) nd ρ v.proj atV
  have extR := e.diagonal_moved S T db (dim.trans (C.dimension B).symm) nd ρ r.proj atR
  have extV := f.diagonal_moved S Y dc (dim.trans localDim.symm) nd ρ v.proj atV
  let R := fun P : I => P.extended f
  let Q := fun P : I => (P.toPair.extend f).model
  let W := fun P : I => (P.models f dim localDim nd).rational
  let Z := fun P : I => (P.models f dim localDim nd).localModel
  have agree (P : I) : (W P).incl = P.toPair.map := (P.models f dim localDim nd).incl
  have compatibility (P : I) (x : isometries (gram (D := P.algebra) (d:F))) (i j : Fin 3) :
      (Z P).incl (((l P).proj (q P x)).val.val i j) = f.ι ((W P).incl (x.val.val i j)) := by
    rw [entries]
    exact (P.models f dim localDim nd).entry _
  have assembled := assemble (d := d) (b := b) (c := c) (S := S) (T := T) (Y := Y)
    (E := E) (R := R) (s := s) B C e f top tv cr cn r ci cp v vi vp ρ dense
    extR extV W agree Q Z q η l fac compatibility hs hv normalV square roots
  obtain ⟨_,nv,t,gen,cm,⟨family⟩⟩ := assembled
  have : Group.IsPerfect U := normalV.perfect nv
  have : IsSimpleGroup (U ⧸ Subgroup.center U) := normalV.simple nv
  have : ∀ P : I, Group.IsPerfect (isometries (gram (D := P.extended f) (c:L))) :=
    fun P => plane_perfect (Q P) c
      (show (P.toPair.extend f).a ≠ 0 by
        rw [P.toPair.extend_fst]
        exact (map_ne_zero τ).mpr (neg_ne_zero.mpr P.fst))
      (show (P.toPair.extend f).b ≠ 0 by
        rw [P.toPair.extend_snd]
        exact (map_ne_zero τ).mpr (neg_ne_zero.mpr P.snd)) square
  have cmatrix := complete_normed L (Mat X)
  have centralV := central.centrality ρ Λ v compact dense (dense_commutator_of_rational dense)
    (factor_closed v vi vp)
  let α := fun P : I => columnEquiv P.toPair.model d
  exact (family.reparam α).lattice_invariance (V := Λ') (w := v) compact dense cv
    (fun P => change_dense (q P) (α P) (dq P)) ct (fun P x => diag P (α P x))
    levels centralV centralV nv ⟨t,rfl⟩ cm gen plane

set_option maxHeartbeats 1350000 in
theorem albert_of_planes
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (plane : ∀ P : I, ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
        invariantCharacters ((q P).comp (columnEquiv P.toPair.model d).toMonoidHom) (Λ' P) k) :
    ∃ κ : (p ρ Λ).ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : GroupOf ρ Λ) x, κ (g • x) = κ x) ∧
      ∃ j : Ab (congruence ρ Λ compact).ker ≃ₜ+ ZMod 2,
        ∀ x : (congruence ρ Λ compact).ker,
          j (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ Λ compact x)).toAdd := by
  exact (albert_of_planes_invariance B C e f top tv cr cn r ci cp v vi vp ρ dense dim localDim nd db dc atR atV q η l fac entries square roots perfect normalV compact cv dq ct diag levels central
    plane).sign compact size

end
end ACSP.Cayley.Double
