import ACSP.ArithmeticGroup
import ACSP.CompletionCriterion

/-!
# The compact open subgroup is the profinite completion of the lattice

Fixing the identity coset of N is an open condition in the
permutation action. On the lattice this condition cuts out N itself.
-/
namespace ACSP.Arithmetic
open Topology Equiv Levels
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (U : OpenSubgroup G)

abbrev level := U.toSubgroup.comap (p ρ U)

def atLattice : lattice ρ U →* level ρ U := atLevel (j ρ U) (level ρ U)

theorem level_open : IsOpen (level ρ U : Set (GroupOf ρ U)) :=
  U.isOpen.preimage (projection_continuous _ _)

theorem lattice_dense : DenseRange (atLattice ρ U) :=
  dense_atLevel (rational_dense _ _) (level_open ρ U)

theorem lattice_detects : detects (atLattice ρ U) := by
  intro N
  let pt := base ρ U N
  let f := fun g : level ρ U => action ρ (cosetAction ρ U) g.val pt
  have c : Continuous f :=
    (eval_continuous pt).comp ((action_continuous ρ (cosetAction ρ U)).comp continuous_subtype_val)
  refine ⟨f ⁻¹' {pt},(isOpen_discrete _).preimage c,?_,fun x hx => (coset_test ρ U N x).mp hx⟩
  change action ρ (cosetAction ρ U) 1 pt = pt
  rw [map_one]
  rfl

variable [T2Space G] [TotallyDisconnectedSpace G] (cp : IsCompact (U : Set G))

def latticeEquiv (cp : IsCompact (U : Set G)) : Hat (lattice ρ U) ≃ₜ* level ρ U :=
  letI : CompactSpace (level ρ U) := isCompact_iff_compactSpace.mp (compact ρ U cp)
  completionEquiv (atLattice ρ U) (lattice_dense ρ U) (lattice_detects ρ U)

theorem latticeEquiv_apply (x : lattice ρ U) :
    latticeEquiv ρ U cp (inclusion (lattice ρ U) x) = atLattice ρ U x := by
  have : CompactSpace (level ρ U) := isCompact_iff_compactSpace.mp (compact ρ U cp)
  exact hatMap_apply (atLattice ρ U) x

/-- This map is defined without the permutation action. -/
def congruence (cp : IsCompact (U : Set G)) : Hat (lattice ρ U) →* U.toSubgroup :=
  letI : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  hatMap (atLevel ρ U.toSubgroup)

omit [T2Space G] in
theorem congruence_continuous : Continuous (congruence ρ U cp) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  exact hatMap_continuous (atLevel ρ U.toSubgroup)

omit [T2Space G] in
theorem congruence_apply (x : lattice ρ U) :
    congruence ρ U cp (inclusion (lattice ρ U) x) = atLevel ρ U.toSubgroup x := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  exact hatMap_apply (atLevel ρ U.toSubgroup) x

theorem comparison (x : Hat (lattice ρ U)) :
    p ρ U (latticeEquiv ρ U cp x).val = (congruence ρ U cp x).val := by
  have c : Continuous (fun y => p ρ U (latticeEquiv ρ U cp y).val) :=
    (projection_continuous _ _).comp (continuous_subtype_val.comp (latticeEquiv ρ U cp).continuous)
  have d : Continuous (fun y => (congruence ρ U cp y).val) :=
    continuous_subtype_val.comp (congruence_continuous ρ U cp)
  refine (inclusion_dense (lattice ρ U)).induction_on x (isClosed_eq c d) ?_
  intro y
  rw [latticeEquiv_apply,congruence_apply]
  rfl

end
end ACSP.Arithmetic
