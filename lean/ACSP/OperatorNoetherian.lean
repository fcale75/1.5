import ACSP.OperatorSpan

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type}
namespace Operators
variable (t : ι → Module.End k V)

theorem generated_iff {M : Submodule k V} (h : invariantSpace t M) :
    generated t M ↔ (over t h).FG := by
  constructor
  · rintro ⟨s,hs,g⟩
    exact ⟨s,le_antisymm (Submodule.span_le.mpr (fun x hx => hs x hx))
      (show M ≤ (Submodule.span (ring t) (s : Set V)).restrictScalars k from
        g _ (restrict t _) (fun _ hx => Submodule.subset_span hx))⟩
  · rintro ⟨s,e⟩
    refine ⟨s,fun x hx => ?_,fun N hn sub => ?_⟩
    · change x ∈ over t h
      rw [← e]
      exact Submodule.subset_span hx
    · change over t h ≤ over t hn
      rw [← e]
      exact Submodule.span_le.mpr (fun x hx => sub x hx)

open scoped IsMulCommutative in
theorem noetherian [Finite ι] (comm : ∀ i j, Commute (t i) (t j)) :
    IsNoetherianRing (ring t) := by
  have pw : (Set.range t).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact comm i j
  have := Algebra.isMulCommutative_adjoin k pw
  have fg : (ring t).FG := Subalgebra.fg_def.mpr ⟨_,Set.finite_range t,rfl⟩
  have : Algebra.FiniteType k (ring t) := ⟨(ring t).fg_top.mpr fg⟩
  exact Algebra.FiniteType.isNoetherianRing k _

theorem subspace [Finite ι] (comm : ∀ i j, Commute (t i) (t j))
    {M N : Submodule k V} (h : invariantSpace t M) (g : generated t M)
    (u : invariantSpace t N) (sub : N ≤ M) : generated t N := by
  have := noetherian t comm
  exact (generated_iff t u).mpr (((generated_iff t h).mp g).of_le (show over t u ≤ over t h from sub))

end Operators
end
end ACSP.Polarization.Finiteness
