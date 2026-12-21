import ACSP.ProductTransport

/-!
# The simultaneous split direct factor in a closed adelic subgroup

The inclusion of the product is specified by the choice of bases.
Recover the inverse projection by undoing conjugation separately at
each place, then lifting through the embedding of the small group.
-/
namespace ACSP.Detection.FactorFamily
open Topology
noncomputable section
variable {I G C H L : Type} [Fintype I] [Group G] [Group C] [Group H] [Group L]
    [TopologicalSpace G] [TopologicalSpace C] [TopologicalSpace H] [TopologicalSpace L]
    [ContinuousMul L] [IsTopologicalGroup G]
    (D : FactorFamily I L G) (j : H →* L) (η : C →* G) (σ : (I → H) →* C)

theorem subgroup_product (emb : IsEmbedding η) (inc : IsEmbedding j)
    (ct : ∀ i, Continuous (D.place i).incl) (pr : ∀ i, Continuous (D.place i).proj)
    (a : I → L) (S : I → Subgroup L)
    (test : ∀ i x, a i * x * (a i)⁻¹ ∈ S i ↔ x ∈ j.range)
    (project : ∀ y : C, ∀ i, (D.place i).proj (η y) ∈ S i)
    (value : ∀ x, η (σ x) = D.product a * D.diagonal j x * (D.product a)⁻¹) :
    ∃ v : Factor (I → H) C, v.incl = σ ∧ Continuous v.incl ∧ Continuous v.proj ∧
      ∀ y i, j (v.proj y i) = (a i)⁻¹ * (D.place i).proj (η y) * a i := by
  let p (i : I) := (MulAut.conj (a i)⁻¹).toMonoidHom.comp ((D.place i).proj.comp η)
  have calcP (i : I) (y : C) : p i y = (a i)⁻¹ * (D.place i).proj (η y) * a i := by
    change (a i)⁻¹ * _ * ((a i)⁻¹)⁻¹ = _
    rw [inv_inv,MonoidHom.comp_apply]
  have mem (i : I) (y : C) : p i y ∈ j.range := by
    apply (test i _).mp
    rw [calcP]
    simpa [mul_assoc] using project y i
  choose r hr using fun i => lift_inclusion j inc.injective (p i) (mem i)
  let R := MonoidHom.pi r
  have left (x : I → H) : R (σ x) = x := by
    funext i
    apply inc.injective
    change j (r i (σ x)) = _
    rw [hr,calcP,value,map_mul,map_inv,map_mul,D.projection]
    change (a i)⁻¹ * (a i * (D.place i).proj (D.product (fun k => j (x k))) * (a i)⁻¹) * a i = _
    rw [D.projection]
    group
  have apart (x : I → H) (y : C) (h : R y = 1) : Commute (σ x) y := by
    have zero (i : I) : (D.place i).proj (η y) = 1 := by
      have z : j (r i y) = j 1 := congrArg j (congrFun h i)
      rw [hr,map_one] at z
      exact (MulAut.conj (a i)⁻¹).injective (z.trans (map_one _).symm)
    apply emb.injective
    rw [map_mul,map_mul,value,D.conjugate_diagonal]
    apply Commute.list_prod_left
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact (D.place i).apart _ _ (zero i)
  refine ⟨⟨σ,R,left,apart⟩,rfl,?_,?_,fun y i => (hr i y).trans (calcP i y)⟩
  · change Continuous σ
    apply emb.isInducing.continuous_iff.mpr
    rw [show η ∘ σ = _ from funext value]
    have c : Continuous (D.diagonal j) :=
      (D.continuous ct).comp (continuous_pi fun i => inc.continuous.comp (continuous_apply i))
    exact (continuous_const.mul c).mul continuous_const
  change Continuous R
  refine continuous_pi fun i => inc.isInducing.continuous_iff.mpr ?_
  change Continuous (j ∘ r i)
  rw [show j ∘ r i = p i from funext (hr i),show ⇑(p i) = _ from funext (calcP i)]
  exact (continuous_const.mul ((pr i).comp emb.continuous)).mul continuous_const

end
end ACSP.Detection.FactorFamily

