import ACSP.CocycleRectangle

/-!
# Continuity of a Borel cochain with continuous coboundary

For a small x, choose g so that g and xg lie in a common open set
where the values of f generically lie in a small ball. The identity
f(x) = f(xg) - f(g) + δf(x,g) then controls f at the identity.
-/
namespace ACSP.Kernel
open Topology Filter Set ACSP.Category TopologicalSpace
noncomputable section
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [BaireSpace G]

theorem small_ball (f : G → Circle) (m : Measurable f) {ε : ℝ} (e : 0 < ε)
    {V : Set G} (o : IsOpen V) (n : V.Nonempty) :
    ∃ (a : Circle) (W : Set G), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ᶠ g in residual G, g ∈ W → dist (f g) a < ε := by
  let A := fun i => {g | dist (f g) (denseSeq Circle i) < ε}
  have big : ∃ i, ¬ IsMeagre (V ∩ A i) := by
    by_contra! bad
    apply not_isMeagre_of_isOpen o n
    refine IsMeagre.mono ?_ (isMeagre_iUnion bad)
    intro x hx
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Circle) (f x) ε e
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  obtain ⟨i,hi⟩ := big
  have b : MeasurableSet (A i) := Metric.isOpen_ball.measurableSet.preimage m
  exact ⟨_,large_open b.baireMeasurableSet o hi⟩

variable [Group G] [IsTopologicalGroup G]

omit [MeasurableSpace G] [BorelSpace G] in
theorem overlap {W : Set G} (o : IsOpen W) (n : W.Nonempty) {P : G → Prop}
    (h : ∀ᶠ g in residual G, g ∈ W → P g) :
    ∀ᶠ x in 𝓝 (1 : G), ∃ g ∈ W, x*g ∈ W ∧ P g ∧ P (x*g) := by
  obtain ⟨a,ha⟩ := n
  have t : IsOpen {x : G | x*a ∈ W} := o.preimage (continuous_id.mul continuous_const)
  filter_upwards [t.mem_nhds (show (1:G)*a ∈ W by rwa [one_mul])] with x hx
  have r := (tendsto_residual_of_isOpenMap (continuous_const.mul continuous_id)
    (isOpenMap_mul_left x)).eventually h
  have p : IsOpen (W ∩ {g : G | x*g ∈ W}) := o.inter
    (o.preimage (continuous_const.mul continuous_id))
  obtain ⟨g,⟨hg,hxg⟩,u,v⟩ := meet_open p ⟨a,ha,hx⟩ (h.and r)
  exact ⟨g,hg,hxg,u hg,v hxg⟩

theorem cochain_continuous {f : G → Circle} (m : Measurable f)
    {b : G × G → Circle} (c : Continuous b)
    (eq : ∀ x y, f x + f y - f (x*y) = b (x,y)) : Continuous f := by
  have one : b (1,1) = f 1 := by simpa using (eq 1 1).symm
  have at_one : ContinuousAt f 1 := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have small : IsOpen {z : G × G | dist (b z) (f 1) < ε/3} :=
      isOpen_lt (c.dist continuous_const) continuous_const
    obtain ⟨U,V,u,v,hu,hv,sub⟩ := isOpen_prod_iff.mp small 1 1
      (by change dist (b (1,1)) (f 1) < ε/3; rw [one,dist_self]; positivity)
    obtain ⟨a,W,o,n,s,h⟩ := small_ball f m (show 0 < ε/3 by positivity) v ⟨1,hv⟩
    filter_upwards [u.mem_nhds hu,overlap o n h] with x hx data
    obtain ⟨g,hg,_,r,t⟩ := data
    have near : dist (b (x,g)) (f 1) < ε/3 := sub ⟨hx,s hg⟩
    have d : dist (f x) (b (x,g)) = dist (f (x*g)) (f g) := by
      rw [dist_eq_norm,dist_eq_norm,← eq]
      congr 1
      abel
    linarith [dist_triangle (f x) (b (x,g)) (f 1),dist_triangle_right (f (x*g)) (f g) a]
  apply continuous_iff_continuousAt.mpr
  intro x
  have ct : ContinuousAt (fun y => f (x⁻¹*y)) x :=
    at_one.comp_of_eq (continuous_const.mul continuous_id).continuousAt (inv_mul_cancel x)
  have r : ContinuousAt (fun y => b (x,x⁻¹*y)) x :=
    (c.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousAt
  have h : f = fun y => f x + f (x⁻¹*y) - b (x,x⁻¹*y) := by
    funext y
    rw [← eq,sub_sub_cancel,mul_inv_cancel_left]
  exact h.symm ▸ (continuousAt_const.add ct).sub r

end
end ACSP.Kernel
