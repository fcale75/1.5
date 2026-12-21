import ACSP.CompactClasses

/-! # Compact representatives from compactness of the definite quotient -/
namespace ACSP.ClassSet
open Topology
variable {A T N : Type} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Group N] [TopologicalSpace N] [T2Space N]

theorem CompactClasses.of_quotient (Δ : Subgroup T) (cp : CompactSpace (T ⧸ Δ))
    [LocallyCompactSpace T] : CompactClasses Δ := by
  let π := (QuotientGroup.mk : T → T ⧸ Δ)
  have cover (x : T) : ∃ U : Set T, IsCompact U ∧ x ∈ interior U := by
    obtain ⟨U,c,n⟩ := exists_compact_mem_nhds x
    exact ⟨U,c,mem_interior_iff_mem_nhds.mpr n⟩
  choose U c h using cover
  have all : Set.univ ⊆ ⋃ x, π '' interior (U x) := by
    intro y _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    exact Set.mem_iUnion.mpr ⟨x,x,h x,rfl⟩
  obtain ⟨S,sub⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => QuotientGroup.isOpenMap_coe _ isOpen_interior) all
  let C := ⋃ x ∈ S, U x
  have compact : IsCompact C := S.finite_toSet.isCompact_biUnion (fun x _ => c x)
  refine ⟨Inv.inv '' C,compact.image continuous_inv,fun t => ?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := Set.mem_iUnion₂.mp (sub (Set.mem_univ (π t⁻¹)))
  have mem := QuotientGroup.eq.mp e.symm
  rw [inv_inv] at mem
  exact ⟨t*y,mem,y⁻¹,⟨y,Set.mem_iUnion₂.mpr ⟨x,hx,interior_subset hy⟩,rfl⟩,
    (mul_inv_cancel_right t y).symm⟩

theorem CompactClasses.of_kernel {e : T →* A} {ν : A →* N} (emb : IsEmbedding e)
    (ker : e.range = ν.ker) (cont : Continuous ν)
    (Δ : Subgroup T) (cp : CompactSpace (T ⧸ Δ)) : CompactClasses Δ := by
  have cl : IsClosed (Set.range e) := by
    change IsClosed (e.range : Set A)
    rw [ker]
    exact isClosed_eq cont continuous_const
  let _ := (show IsClosedEmbedding e from ⟨emb,cl⟩).locallyCompactSpace
  exact of_quotient Δ cp

end ACSP.ClassSet
