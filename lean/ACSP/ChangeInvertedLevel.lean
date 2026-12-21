import ACSP.InvertedLevel
import ACSP.CentralAfterInverting
import ACSP.AdelicGroups

/-! # Independence of the level after inverting a prime

Intersect the given subgroup with the lattice at the original level.
The intersection still has finite index there because the original
level is compact modulo the inverted factor.
-/
namespace ACSP.Arithmetic
open Topology
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {H : Subgroup G} [H.Normal] {U V : OpenSubgroup G}

theorem inverted_rel_index (ρ : R →* G) (H : Subgroup G) [H.Normal]
    (U V : OpenSubgroup G) (cp : IsCompact (U : Set G)) :
    ((V.toSubgroup ⊔ H).comap ρ).IsFiniteRelIndex ((U.toSubgroup ⊔ H).comap ρ) := by
  have op : IsOpen ((V.toSubgroup ⊔ H : Subgroup G) : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset (V.isOpen.mem_nhds V.one_mem) (show V.toSubgroup ≤ _ from le_sup_left))
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  exact inverted_index ρ (MonoidHom.id G) ρ (fun _ => rfl) U H cp _ op
    (fun g hg => ⟨g,(le_sup_right : H ≤ V.toSubgroup ⊔ H) hg,rfl⟩)

theorem InvertedCSP.change (h : InvertedCSP ρ H U) (cp : IsCompact (U : Set G))
    (V : OpenSubgroup G) : InvertedCSP ρ H V := by
  intro K fin
  let A := (U.toSubgroup ⊔ H).comap ρ
  let B := (V.toSubgroup ⊔ H).comap ρ
  let L := K.map B.subtype
  have idx : L.IsFiniteRelIndex B := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
    unfold L Subgroup.subgroupOf
    rwa [Subgroup.comap_map_eq_self_of_injective B.subtype_injective]
  have rel : L.IsFiniteRelIndex A := idx.trans (inverted_rel_index ρ H U V cp)
  obtain ⟨W,hw⟩ := h (L.subgroupOf A) (Subgroup.isFiniteRelIndex_iff_finiteIndex.mp rel)
  refine ⟨W ⊓ U,fun x hx => ?_⟩
  rw [OpenSubgroup.toSubgroup_inf] at hx
  have ha : x.val ∈ A := sup_le_sup_right (α := Subgroup G) inf_le_right H hx
  have l : x.val ∈ L := hw ⟨x.val,ha⟩ (sup_le_sup_right (α := Subgroup G) inf_le_left H hx)
  obtain ⟨y,hy,eq⟩ := l
  exact (show y = x from Subtype.ext eq) ▸ hy

variable {ι : Type} {M : LocalGroups ι}

/-- It suffices to know the congruence theorem for a single compact open level. -/
def InvertedAt (ρ : R →* M.H) (v : ι) : Prop :=
  ∃ U : OpenSubgroup M.H, IsCompact (U : Set M.H) ∧ InvertedCSP ρ (M.factor v).incl.range U

theorem InvertedAt.level {ρ : R →* M.H} {v : ι} (h : InvertedAt ρ v)
    (U : OpenSubgroup M.H) : InvertedCSP ρ (M.factor v).incl.range U := by
  obtain ⟨V,cp,csp⟩ := h
  have : (M.factor v).incl.range.Normal := (M.factor v).normal
  exact csp.change cp U

end
end ACSP.Arithmetic
