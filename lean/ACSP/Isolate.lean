import ACSP.Projection
import ACSP.BallRelations

/-!
# Separating the parameters after a difference on the perpendicular

Consider the span of translates by the perpendicular group. A vector
in that span with compact support avoiding frequency zero splits
inside the span according to the finitely many square classes.
If a linear map sees this vector, it sees one of the parts.
-/
namespace ACSP.Balls
open Projection
noncomputable section
variable {X C V H k : Type*} [TopologicalSpace X] [Field k] [Finite C]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]

theorem isolate (ev : V →ₗ[k] X → k) (inj : Function.Injective ev)
    (label : X → C) (lc : IsLocallyConstant label) (W : Submodule k V)
    (r : V →ₗ[k] H) {v : V} (hv : v ∈ W) (seen : r v ≠ 0)
    (cp : IsCompact (Function.support (ev v)))
    (sep : ∀ x ∈ Function.support (ev v), ∀ y ∈ Function.support (ev v),
      label x ≠ label y → ∃ f, Acts (W.map ev) f ∧ f x ≠ f y) :
    ∃ c : C, ∃ z ∈ W, r z ≠ 0 ∧ ∀ x, label x ≠ c → ev z x = 0 := by
  classical
  let _ := Fintype.ofFinite C
  let S := Function.support (ev v)
  let A := fun c => S ∩ (label ⁻¹' {c})
  have cut_one (c : C) : ∃ z ∈ W, ev z = (A c).indicator (ev v) := by
    change (A c).indicator (ev v) ∈ W.map ev
    apply cut (W := W.map ev) (v := ev v) (cp.inter_right (lc.isClosed_fiber c))
      (cp.inter_right (lc.isOpen_fiber c).isClosed_compl) _ ⟨v,hv,rfl⟩
    · intro x hx
      by_cases h : label x = c
      · exact Or.inl ⟨hx,h⟩
      exact Or.inr ⟨hx,h⟩
    · rintro x ⟨hx,eq⟩ y ⟨hy,ne⟩
      exact sep x hx y hy (fun h => ne (h.symm.trans (show label x = c from eq)))
  choose z mem val using cut_one
  have add : ∑ c, z c = v := by
    apply inj
    rw [map_sum]
    funext x
    rw [Finset.sum_apply,Finset.sum_eq_single (label x)]
    · rw [val]
      by_cases h : ev v x = 0
      · simp [A,h]
      exact Set.indicator_of_mem (show x ∈ A (label x) from ⟨h,rfl⟩) _
    · intro c _ ne
      rw [val]
      exact Set.indicator_of_notMem (fun h => ne (show label x = c from h.2).symm) _
    · simp
  have ex : ∃ c, r (z c) ≠ 0 := by
    by_contra! none
    exact seen (by rw [← add,map_sum]; simp [none])
  obtain ⟨c,hc⟩ := ex
  refine ⟨c,z c,mem c,hc,fun x hx => ?_⟩
  rw [val]
  exact Set.indicator_of_notMem (fun h => hx h.2) _

end
end ACSP.Balls
