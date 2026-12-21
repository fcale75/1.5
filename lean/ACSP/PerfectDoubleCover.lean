import ACSP.WeilComparison
import ACSP.CentralExtensionClass

/-! # A nonsplit double cover of a perfect group has dense commutator subgroup -/
namespace ACSP.Cover
open Topology
open scoped commutatorElement
variable {E H A : Type} [Group E] [Group H] [Group A] [TopologicalSpace E]
    [TopologicalSpace A] [TopologicalSpace H] [IsTopologicalGroup E]
    [Group.IsPerfect H] {p : E →* H} {σ : E}

/-- If the closed commutator subgroup missed the sign, it would
give a continuous section. -/
theorem DoubleCover.derived (c : DoubleCover p σ) :
    (commutator E).topologicalClosure = ⊤ := by
  have full : (commutator E).map p = ⊤ := by
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr c.onto]
    exact Group.IsPerfect.commutator_eq_top (G := H)
  apply closed_surjective c _ (Subgroup.isClosed_topologicalClosure _)
  intro h
  obtain ⟨x,hx,e⟩ := Subgroup.mem_map.mp (show h ∈ (commutator E).map p by
    rw [full]; trivial)
  exact ⟨x,(commutator E).le_topologicalClosure hx,e⟩

theorem DoubleCover.derived_image [IsTopologicalGroup A] (c : DoubleCover p σ)
    (i : E →* A) (ct : Continuous i) (x : E) :
    i x ∈ (commutator A).topologicalClosure := by
  have le : commutator E ≤ (commutator A).comap i := by
    rw [← Subgroup.map_le_iff_le_comap,commutator_def,Subgroup.map_commutator,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have h : (commutator E).topologicalClosure ≤ (commutator A).topologicalClosure.comap i :=
    (commutator E).topologicalClosure_minimal
      (le.trans (Subgroup.comap_mono (commutator A).le_topologicalClosure))
      ((commutator A).isClosed_topologicalClosure.preimage ct)
  exact h (show x ∈ (commutator E).topologicalClosure from c.derived.symm ▸ Subgroup.mem_top x)

end ACSP.Cover
