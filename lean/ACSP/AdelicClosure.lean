import ACSP.ArithmeticFunctor
import ACSP.LatticeTheorem

/-!
# The two completions of a rational subgroup

Use the closure of its rational points as its congruence group.
Strong approximation for that subgroup is needed to identify local
factors in the closure. It is unnecessary for constructing the map
to the ambient arithmetic completion.
-/
namespace ACSP.Arithmetic
open Topology
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (S : Subgroup R) (U : OpenSubgroup G)

abbrev adelic := (S.map ρ).topologicalClosure

def diagonal : S →* adelic ρ S :=
  (ρ.comp S.subtype).codRestrict _ fun x => (S.map ρ).le_topologicalClosure ⟨_,x.property,rfl⟩

theorem diagonal_dense : DenseRange (diagonal ρ S) := by
  intro y
  rw [closure_subtype]
  have h : Subtype.val '' Set.range (diagonal ρ S) = (S.map ρ : Set G) := by
    ext g
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  rw [h]
  exact y.property

def sublevel : OpenSubgroup (adelic ρ S) where
  toSubgroup := U.toSubgroup.comap (adelic ρ S).subtype
  isOpen' := U.isOpen.preimage continuous_subtype_val

theorem sublevel_compact (cp : IsCompact (U : Set G)) :
    IsCompact (sublevel ρ S U : Set (adelic ρ S)) :=
  (IsClosedEmbedding.subtypeVal (p := fun x => x ∈ adelic ρ S)
    ((S.map ρ).isClosed_topologicalClosure)).isCompact_preimage cp

abbrev subCompletion := GroupOf (diagonal ρ S) (sublevel ρ S U)
abbrev subρ : subCompletion ρ S U →* adelic ρ S := p (diagonal ρ S) (sublevel ρ S U)
abbrev subj : S →* subCompletion ρ S U := j (diagonal ρ S) (sublevel ρ S U)

variable [T2Space G] (cp : IsCompact (U : Set G))

include cp in
theorem subproperties : Function.Surjective (subρ ρ S U) ∧
    IsOpenMap (subρ ρ S U) ∧ IsProperMap (subρ ρ S U) :=
  properties _ _ (sublevel_compact ρ S U cp) (diagonal_dense ρ S)

include cp in
theorem subcompact : CompactSpace (subρ ρ S U).ker :=
  compact_kernel _ _ (sublevel_compact ρ S U cp)

variable [TotallyDisconnectedSpace G]

include cp in
theorem submap_exists :
    ∃ F : subCompletion ρ S U →* GroupOf ρ U, Continuous F ∧
      (∀ x : S, F (subj ρ S U x) = j ρ U x.val) ∧
      ∀ y, p ρ U (F y) = (subρ ρ S U y).val :=
  completion_map (diagonal ρ S) (sublevel ρ S U) (sublevel_compact ρ S U cp)
    ρ U cp (i := S.subtype) (η := (adelic ρ S).subtype)
    continuous_subtype_val (fun _ => rfl) (fun _ h => h)

def submap (cp : IsCompact (U : Set G)) : subCompletion ρ S U →* GroupOf ρ U :=
  (submap_exists ρ S U cp).choose

theorem submap_continuous : Continuous (submap ρ S U cp) :=
  (submap_exists ρ S U cp).choose_spec.1

theorem submap_apply (x : S) : submap ρ S U cp (subj ρ S U x) = j ρ U x.val :=
  (submap_exists ρ S U cp).choose_spec.2.1 x

theorem submap_projection (y : subCompletion ρ S U) :
    p ρ U (submap ρ S U cp y) = (subρ ρ S U y).val :=
  (submap_exists ρ S U cp).choose_spec.2.2 y

end
end ACSP.Arithmetic
