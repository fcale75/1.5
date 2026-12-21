import ACSP.Completion
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Permutations of a discrete set

Record a permutation and its inverse. Their image in two copies
of the function space is closed. Thus bounds by finite sets at each
point, in both directions, give a compact set of permutations.
-/
namespace ACSP.Arithmetic
open Equiv Topology Set
noncomputable section
variable {X : Type*}

def record (g : Perm X) : (X → X) × (X → X) := (g,g.symm)

variable [TopologicalSpace X]

scoped instance permTopology : TopologicalSpace (Perm X) :=
  TopologicalSpace.induced record inferInstance

theorem record_embedding : IsEmbedding (record (X := X)) :=
  ⟨IsInducing.induced _,fun _ _ h => Equiv.ext (congrFun (congrArg Prod.fst h))⟩

theorem eval_continuous (x : X) : Continuous (fun g : Perm X => g x) :=
  (continuous_apply x).comp record_embedding.continuous.fst

variable [DiscreteTopology X]

theorem eval_variable {S : Type*} [TopologicalSpace S] {f : S → X → X} {g : S → X}
    (cf : Continuous f) (cg : Continuous g) : Continuous (fun s => f s (g s)) := by
  have e : Continuous (fun p : (X → X) × X => p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun x => continuous_apply x
  exact e.comp (cf.prodMk cg)

scoped instance permGroup : IsTopologicalGroup (Perm X) where
  continuous_mul := by
    apply record_embedding.isInducing.continuous_iff.mpr
    have c := record_embedding (X := X) |>.continuous
    apply Continuous.prodMk
    · apply continuous_pi
      intro x
      exact eval_variable (f := fun p : Perm X × Perm X => (record p.1).1)
        (g := fun p => p.2 x) (c.fst.comp continuous_fst)
        ((eval_continuous x).comp continuous_snd)
    · apply continuous_pi
      intro x
      exact eval_variable (f := fun p : Perm X × Perm X => (record p.2).2)
        (g := fun p => (record p.1).2 x) (c.snd.comp continuous_snd)
        ((continuous_apply x).comp (c.snd.comp continuous_fst))
  continuous_inv := by
    apply record_embedding.isInducing.continuous_iff.mpr
    exact record_embedding.continuous.snd.prodMk record_embedding.continuous.fst

scoped instance permHausdorff : T2Space (Perm X) := record_embedding.t2Space
scoped instance permDisconnected : TotallyDisconnectedSpace (Perm X) :=
  ⟨record_embedding.isTotallyDisconnected (fun _ _ h => h.subsingleton)⟩

theorem record_closed : IsClosedEmbedding (record (X := X)) := by
  let A (x : X) := {p : (X → X) × (X → X) | p.1 (p.2 x) = x ∧ p.2 (p.1 x) = x}
  have r : Set.range (record (X := X)) = ⋂ x, A x := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨g,rfl⟩ x
      exact ⟨g.apply_symm_apply x,g.symm_apply_apply x⟩
    intro h
    exact ⟨⟨p.1,p.2,fun x => (h x).2,fun x => (h x).1⟩,rfl⟩
  refine ⟨record_embedding,?_⟩
  rw [r]
  exact isClosed_iInter fun x =>
    (isClosed_eq (eval_variable continuous_fst ((continuous_apply x).comp continuous_snd))
      continuous_const).inter
    (isClosed_eq (eval_variable continuous_snd ((continuous_apply x).comp continuous_fst))
      continuous_const)

theorem compact_bounds (s : X → Set X) (fin : ∀ x, (s x).Finite) :
    IsCompact {g : Perm X | (∀ x, g x ∈ s x) ∧ ∀ x, g⁻¹ x ∈ s x} := by
  have c := isCompact_univ_pi fun i => (fin i).isCompact
  have e : {g : Perm X | (∀ x, g x ∈ s x) ∧ ∀ x, g⁻¹ x ∈ s x} =
      record ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi s)) := by
    ext g
    simp [record,Set.mem_pi]
  rw [e]
  exact record_closed.isCompact_preimage (c.prod c)

end
end ACSP.Arithmetic
