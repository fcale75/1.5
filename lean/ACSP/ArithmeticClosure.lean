import ACSP.PermutationTopology

/-!
# The arithmetic completion as a closed group

Take the closure of the diagonal map to the finite adelic group
and a permutation group. If the arithmetic subgroup has finite
orbits, the inverse image of the given compact open is compact.
-/
namespace ACSP.Arithmetic
open Topology Equiv Set
noncomputable section
variable {R G X : Type*} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [DiscreteTopology X] (ρ : R →* G) (a : R →* Perm X)

abbrev ClosedGroup := (ρ.prod a).range.topologicalClosure

def rational : R →* ClosedGroup ρ a :=
  (ρ.prod a).codRestrict _ (fun r => (ρ.prod a).range.le_topologicalClosure ⟨r,rfl⟩)

def projection : ClosedGroup ρ a →* G :=
  (MonoidHom.fst G (Perm X)).comp (ClosedGroup ρ a).subtype

def action : ClosedGroup ρ a →* Perm X :=
  (MonoidHom.snd G (Perm X)).comp (ClosedGroup ρ a).subtype

theorem projection_apply (g : R) : projection ρ a (rational ρ a g) = ρ g := rfl
theorem action_apply (g : R) : action ρ a (rational ρ a g) = a g := rfl

theorem projection_continuous : Continuous (projection ρ a) :=
  continuous_subtype_val.fst

theorem action_continuous : Continuous (action ρ a) :=
  continuous_subtype_val.snd

theorem rational_dense : DenseRange (rational ρ a) := by
  intro x
  rw [closure_subtype]
  have e : Subtype.val '' Set.range (rational ρ a) = Set.range (ρ.prod a) := by
    rw [← Set.range_comp]
    rfl
  rw [e]
  exact x.property

variable (U : OpenSubgroup G)
def orbit (x : X) : Set X := (fun g => a g x) '' (ρ ⁻¹' (U : Set G))

omit [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] in
theorem orbit_of_mem {g : R} (hg : ρ g ∈ U) (x : X) : a g x ∈ orbit ρ a U x :=
  ⟨g,hg,rfl⟩

theorem compact_preimage (cp : IsCompact (U : Set G)) (fin : ∀ x, (orbit ρ a U x).Finite) :
    IsCompact (projection ρ a ⁻¹' (U : Set G)) := by
  let A := {g : Perm X | (∀ x, g x ∈ orbit ρ a U x) ∧ ∀ x, g⁻¹ x ∈ orbit ρ a U x}
  have c : IsCompact A := compact_bounds _ fin
  have closed : IsClosed {g : ClosedGroup ρ a | projection ρ a g ∉ U ∨ action ρ a g ∈ A} :=
    (U.isOpen.isClosed_compl.preimage (projection_continuous ρ a)).union
      (c.isClosed.preimage (action_continuous ρ a))
  have inc (g : ClosedGroup ρ a) : projection ρ a g ∉ U ∨ action ρ a g ∈ A := by
    refine (rational_dense ρ a).induction_on g closed ?_
    intro r
    by_cases hr : ρ r ∈ U
    · right
      refine ⟨orbit_of_mem ρ a U hr,fun x => ?_⟩
      rw [action_apply,← map_inv]
      exact orbit_of_mem ρ a U (by rw [map_inv]; exact U.inv_mem hr) x
    exact Or.inl hr
  have emb : IsClosedEmbedding (fun g : ClosedGroup ρ a => g.val) :=
    IsClosedEmbedding.subtypeVal (Subgroup.isClosed_topologicalClosure _)
  exact (emb.isCompact_preimage (cp.prod c)).of_isClosed_subset
    (U.isClosed.preimage (projection_continuous ρ a))
    (fun g hg => ⟨hg,(inc g).resolve_left (not_not.mpr hg)⟩)

end
end ACSP.Arithmetic
