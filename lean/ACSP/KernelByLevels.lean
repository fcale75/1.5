import ACSP.ArithmeticBasis

/-! # The kernel as an intersection of closures of principal congruence sets -/
namespace ACSP.Arithmetic
open Topology Filter
noncomputable section
variable {R G E : Type} [Group R] [Group G] [Group E]
    [TopologicalSpace G] [TopologicalSpace E] (ρ : R →* G) (H : Subgroup G) [H.Normal]
    (i : R →* E) (π : E →* (G ⧸ H))

theorem kernel_by_levels (dense : DenseRange i) (ct : Continuous π)
    (sq : ∀ r, π (i r) = QuotientGroup.mk' H (ρ r))
    (V : ℕ+ → Set G) (cl : ∀ n, IsClopen (V n))
    (sat : ∀ g h : G, g⁻¹*h ∈ H → ∀ n, g ∈ V n ↔ h ∈ V n)
    (sep : ∀ g : G, (∀ n, g ∈ V n) ↔ g ∈ H) (x : E) :
    x ∈ π.ker ↔ ∀ n, x ∈ closure (i '' (ρ ⁻¹' V n)) := by
  let q := QuotientGroup.mk' H
  have eq (n) : q ⁻¹' (q '' V n) = V n := by
    apply Set.Subset.antisymm _ (Set.subset_preimage_image q (V n))
    rintro g ⟨h,mem,e⟩
    exact (sat h g (QuotientGroup.eq.mp e) n).mp mem
  have both (n) : IsClopen (q '' V n) :=
    ⟨(QuotientGroup.isQuotientMap_mk H).isClosed_preimage.mp (by
        change IsClosed (q ⁻¹' (q '' V n))
        rw [eq]; exact (cl n).isClosed),
      (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.mp (by
        change IsOpen (q ⁻¹' (q '' V n))
        rw [eq]; exact (cl n).isOpen)⟩
  have test (n) (r) : π (i r) ∈ q '' V n ↔ ρ r ∈ V n := by
    rw [sq]
    exact Set.ext_iff.mp (eq n) (ρ r)
  constructor
  · intro hx n
    have hx' : π x ∈ q '' V n := ⟨1,(sep 1).mpr H.one_mem n,
      (map_one q).trans (MonoidHom.mem_ker.mp hx).symm⟩
    apply mem_closure_iff.mpr
    intro U op mem
    obtain ⟨r,hr,lev⟩ := dense.exists_mem_open (op.inter ((both n).isOpen.preimage ct))
      ⟨x,mem,hx'⟩
    exact ⟨i r,hr,r,(test n r).mp lev,rfl⟩
  intro hx
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective H (π x)
  apply MonoidHom.mem_ker.mpr
  rw [← hg]
  apply (QuotientGroup.eq_one_iff g).mpr
  rw [← sep]
  intro n
  rw [← eq n,Set.mem_preimage,show q g = π x from hg]
  apply closure_minimal _ ((both n).isClosed.preimage ct) (hx n)
  rintro _ ⟨r,mem,rfl⟩
  exact (test n r).mpr mem

end
end ACSP.Arithmetic
