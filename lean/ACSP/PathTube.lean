import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Group.Basic

/-! # A continuous family of paths at the identity -/
namespace ACSP.Arithmetic
open Topology Filter Set
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem path_tube (f : G × unitInterval → G)
    (h : ∀ t, f (1,t) = 1) (W : Set (G × unitInterval)) (op : IsOpen W)
    (wh : ∀ t, (1,t) ∈ W) (ct : ContinuousOn f W)
    (start : ∀ x, (x,0) ∈ W → f (x,0) = 1)
    (finish : ∀ x, (x,1) ∈ W → f (x,1) = x) :
    LocallyPathConnectedSpace G := by
  have near (U : Set G) (ou : IsOpen U) (e : 1 ∈ U) : pathComponentIn U 1 ∈ 𝓝 (1:G) := by
    have good : IsOpen (W ∩ f ⁻¹' U) := (continuousOn_open_iff op).mp ct U ou
    have sub : {(1:G)} ×ˢ (univ : Set unitInterval) ⊆ W ∩ f ⁻¹' U := by
      rintro ⟨x,t⟩ ⟨hx,_⟩
      have : x = 1 := hx
      subst x
      exact ⟨wh t,show f (1,t) ∈ U by rwa [h]⟩
    obtain ⟨V,Z,ov,_,ev,all,p⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ good sub
    filter_upwards [ov.mem_nhds (ev rfl)] with x hx
    have a (t : unitInterval) : (x,t) ∈ W ∩ f ⁻¹' U := p ⟨hx,all (mem_univ t)⟩
    have c : Continuous (fun t => f (x,t)) := continuous_iff_continuousAt.mpr fun t =>
      (ct.continuousAt (op.mem_nhds (a t).1)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact ⟨⟨⟨fun t => f (x,t),c⟩,start x (a 0).1,finish x (a 1).1⟩,fun t => (a t).2⟩
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U ou hx
  let S := (x * ·) ⁻¹' U
  have n := near S (ou.preimage (continuous_const.mul continuous_id)) (by
    change x*1 ∈ U
    rwa [mul_one])
  have c : ContinuousAt (fun y => x⁻¹*y) x := (continuous_const.mul continuous_id).continuousAt
  rw [← inv_mul_cancel x] at n
  filter_upwards [c.preimage_mem_nhds n] with y hy
  have j : JoinedIn S 1 (x⁻¹*y) := by rw [← inv_mul_cancel x]; exact hy
  have m := (j.map (f := (x * ·)) (continuous_const.mul continuous_id).continuousOn).mono
    (image_preimage_subset _ _)
  rw [mul_one,mul_inv_cancel_left] at m
  exact m

end
end ACSP.Arithmetic
