import ACSP.CocompactFactor
import ACSP.InvertedQuotients

/-! # Strong approximation via one supported noncentral element at every place -/
namespace ACSP.Arithmetic
open Topology
noncomputable section
variable {ι R : Type} [Group R] {L : LocalGroups ι} (ρ : R →* L.H)

theorem dense_of_supported
    (normal : ∀ v, CentralOrFull (L.G v))
    (weak : ∀ v, DenseRange ((L.factor v).proj.comp ρ))
    (supported : ∀ v, ∃ x : L.G v, x ∉ Subgroup.center (L.G v) ∧
      (L.factor v).incl x ∈ closure (Set.range ρ)) : DenseRange ρ := by
  let H := ρ.range.topologicalClosure
  have inc (x : R) : ρ x ∈ H := subset_closure (Set.mem_range_self x)
  have each (v : ι) : (L.factor v).incl.range ≤ H := by
    have hp : DenseRange ((L.factor v).proj.comp H.subtype) := by
      have sub : Set.range ((L.factor v).proj.comp ρ) ⊆
          Set.range ((L.factor v).proj.comp H.subtype) := by
        rintro _ ⟨x,rfl⟩
        exact ⟨⟨ρ x,inc x⟩,rfl⟩
      exact fun y => closure_mono sub (weak v y)
    have nr := (L.factor v).normal_of_dense (L.inclusion v)
      (Subgroup.isClosed_topologicalClosure ρ.range) hp
    rcases normal v _ nr with central|full
    · obtain ⟨x,nx,hx⟩ := supported v
      exact (nx (central (show x ∈ H.comap (L.factor v).incl from hx))).elim
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ H.comap (L.factor v).incl by rw [full]; trivial)
  have h : adelic ρ ⊤ = H := by rw [adelic,Subgroup.map_top]
  intro x
  exact (show x ∈ H by rw [← h]; exact factors_dense (fun v => h.symm ▸ each v) x)

end
end ACSP.Arithmetic
