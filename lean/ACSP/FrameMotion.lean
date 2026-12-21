import ACSP.TwoCharts

/-! # Transport along a continuous family of paths on a compact parameter space -/
namespace ACSP.FrameLift
open Set Topology Filter
noncomputable section
local notation "I" => unitInterval
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

structure Motion (π : E → X) where
  U : Set (X × X)
  op : IsOpen U
  diag : ∀ x, (x,x) ∈ U
  move : X × X → E → E
  ct : ContinuousOn (fun w : (X × X) × E => move w.1 w.2) (U ×ˢ univ)
  fixed : ∀ x e, move (x,x) e = e
  lift : ∀ x y, (x,y) ∈ U → ∀ e, π e = x → π (move (x,y) e) = y

variable {π : E → X} (M : Motion π)
variable {T : Type} [TopologicalSpace T] [CompactSpace T]

theorem Motion.propagate (H : I × T → X) (ct : Continuous H) (P : I → Prop) (init : P 0)
    (step : ∀ r s : I, (∀ u t, (H (r,t),H (Icc.convexComb r s u,t)) ∈ M.U) → P r → P s) :
    P 1 := by
  let F := fun z : (I × I) × (I × T) =>
    (H (z.1.1,z.2.2),H (Icc.convexComb z.1.1 z.1.2 z.2.1,z.2.2))
  have cf : Continuous F := by unfold F; fun_prop
  have lc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    have sub : {(r,r)} ×ˢ (univ : Set (I × T)) ⊆ F ⁻¹' M.U := by
      rintro ⟨p,u,t⟩ ⟨(h : p = (r,r)),_⟩
      subst p
      simpa [F] using M.diag (H (r,t))
    obtain ⟨V,W,ov,_,v,w,h⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (M.op.preimage cf) sub
    have a (x y : I) (xy : (x,y) ∈ V) : P x → P y :=
      step x y (fun u t => @h ((x,y),(u,t)) ⟨xy,w (mem_univ _)⟩)
    have hv : (r,r) ∈ V := v rfl
    have l : Continuous (fun s : I => (s,r)) := continuous_id.prodMk continuous_const
    have b : Continuous (fun s : I => (r,s)) := continuous_const.prodMk continuous_id
    filter_upwards [(l.continuousAt (x := r)).preimage_mem_nhds (ov.mem_nhds hv),
      (b.continuousAt (x := r)).preimage_mem_nhds (ov.mem_nhds hv)] with s hs ht
    exact propext ⟨a s r hs,a r s ht⟩
  exact (lc.apply_eq_of_preconnectedSpace 0 1) ▸ init

end
end ACSP.FrameLift
