import ACSP.ProductExponential

namespace ACSP.RealProduct
open NormedSpace ContinuousLinearMap Topology Filter Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" => (E →L[ℝ] E)
local notation "B" => (E →L[ℝ] E →L[ℝ] E)
variable [CompleteSpace E]

theorem log_exists :
    ∃ f : A → A, f 1 = 0 ∧ ContinuousAt f 1 ∧
      ∀ᶠ a in 𝓝 1, ContinuousAt f a ∧ exp (f a) = a := by
  have hd : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero
  let e := hd.toOpenPartialHomeomorph _
  have h : (0:A) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have one : e 0 = 1 := exp_zero
  have h1 : (1:A) ∈ e.target := one ▸ e.map_source h
  refine ⟨e.symm,one ▸ e.left_inv h,e.symm.continuousAt h1,?_⟩
  filter_upwards [e.open_target.mem_nhds h1] with a ha
  exact ⟨e.symm.continuousAt ha,e.right_inv ha⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem local_paths (m : B) (ι : G → A) (emb : IsEmbedding ι) (one : ι 1 = 1)
    (law : ∀ g, Preserves m (ι g))
    (full : ∀ a b : A, a * b = 1 → b * a = 1 → Preserves m a → a ∈ range ι) :
    LocallyPathConnectedSpace G := by
  obtain ⟨f,f1,c,h⟩ := log_exists (E := E)
  have near : Tendsto ι (𝓝 1) (𝓝 1) := one ▸ emb.continuous.tendsto 1
  have lim : Tendsto f (𝓝 1) (𝓝 0) := f1 ▸ c.tendsto
  have nb : ∀ᶠ g in 𝓝 (1:G), ContinuousAt f (ι g) ∧ exp (f (ι g)) = ι g ∧
      ∀ t : ℝ, flow (f (ι g)) t ∈ range ι := by
    filter_upwards [near.eventually h,(lim.comp near).eventually flow_preserves] with g hg hp
    refine ⟨hg.1,hg.2,fun t => full _ (flow (f (ι g)) (-t)) ?_ ?_ ?_⟩
    · rw [← flow_add,add_neg_cancel,flow_zero]
    · rw [← flow_add,neg_add_cancel,flow_zero]
    · apply hp m
      rw [Function.comp_apply,hg.2]
      exact law _
  obtain ⟨U,hu,op,base⟩ := mem_nhds_iff.mp nb
  let z := fun p : G × unitInterval => flow (f (ι p.1)) p.2.val
  let path := Function.invFun ι ∘ z
  have eq (p : G × unitInterval) (hp : p.1 ∈ U) : ι (path p) = z p :=
    Function.invFun_eq ((hu hp).2.2 p.2.val)
  apply Arithmetic.path_tube path _ (U ×ˢ univ) (op.prod isOpen_univ) (fun _ => ⟨base,trivial⟩)
  · apply emb.continuousOn_iff.mpr
    have ct : ContinuousOn z (U ×ˢ (univ : Set unitInterval)) := by
      intro p hp
      have cg : ContinuousAt (fun q : G × unitInterval => f (ι q.1)) p :=
        ((hu hp.1).1.comp emb.continuous.continuousAt).comp continuous_fst.continuousAt
      have ca : ContinuousAt (fun q : G × unitInterval => q.2.val) p :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      exact (flow_cont.continuousAt.comp (cg.prodMk_nhds ca)).continuousWithinAt
    exact ct.congr fun p hp => eq p hp.1
  · intro g hg
    apply emb.injective
    rw [eq _ hg.1,one]
    exact flow_zero _
  · intro g hg
    apply emb.injective
    rw [eq _ hg.1]
    exact (flow_one _).trans (hu hg.1).2.1
  · intro t
    apply emb.injective
    rw [eq _ base,one]
    change exp (t.val • f (ι 1)) = 1
    rw [one,f1,smul_zero,exp_zero]

end
end ACSP.RealProduct
