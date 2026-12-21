import ACSP.SubgroupTransport

/-!
# Simultaneous transport at a finite set of places

One element of the product conjugates all the local inclusions.
A topological embedding of the smaller adelic group gives a
continuous lift of the product homomorphism.
-/
namespace ACSP.Detection.FactorFamily
open Topology Filter
noncomputable section
variable {I G C H L : Type*} [Fintype I] [Group G] [Group C] [Group H] [Group L]
    (D : FactorFamily I L G) (j : H →* L)

def diagonal : (I → H) →* G :=
  D.product.comp { toFun := fun x i => j (x i)
                   map_one' := funext fun _ => map_one j
                   map_mul' := fun x y => funext fun i => map_mul j (x i) (y i) }

theorem conjugate_diagonal (a : I → L) (x : I → H) :
    D.product a * D.diagonal j x * (D.product a)⁻¹ =
      (Finset.univ.toList.map fun i => (D.place i).incl (a i * j (x i) * (a i)⁻¹)).prod := by
  change D.product a * D.product (fun i => j (x i)) * (D.product a)⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul]
  rfl

theorem inside (a : I → L) (S : I → Subgroup L) (η : C →* G)
    (test : ∀ i x, a i * x * (a i)⁻¹ ∈ S i ↔ x ∈ j.range)
    (span : ∀ i, (S i).map (D.place i).incl ≤ η.range) (x : I → H) :
    D.product a * D.diagonal j x * (D.product a)⁻¹ ∈ η.range := by
  rw [conjugate_diagonal]
  apply Subgroup.list_prod_mem
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact span i ⟨_,(test i _).mpr ⟨x i,rfl⟩,rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace C]
    [TopologicalSpace H] [TopologicalSpace L]

theorem lift (ct : ∀ i, Continuous (D.place i).incl) (cj : Continuous j)
    (a : I → L) (S : I → Subgroup L) (η : C →* G) (emb : IsEmbedding η)
    (test : ∀ i x, a i * x * (a i)⁻¹ ∈ S i ↔ x ∈ j.range)
    (span : ∀ i, (S i).map (D.place i).incl ≤ η.range) :
    ∃ σ : (I → H) →* C, Continuous σ ∧
      ∀ x, η (σ x) = D.product a * D.diagonal j x * (D.product a)⁻¹ := by
  obtain ⟨σ,h⟩ := lift_inclusion η emb.injective (transport (D.product a) (D.diagonal j))
    (D.inside j a S η test span)
  refine ⟨σ,emb.isInducing.continuous_iff.mpr ?_,h⟩
  have c : Continuous (D.diagonal j) :=
    (D.continuous ct).comp (continuous_pi fun i => cj.comp (continuous_apply i))
  rw [show η ∘ σ = _ from funext h]
  exact (continuous_const.mul c).mul continuous_const

omit [TopologicalSpace H] [TopologicalSpace C] in
theorem simultaneous {X : Type*} {l : Filter X} (ct : ∀ i, Continuous (D.place i).incl)
    (p : I → X → L → Prop)
    (near : ∀ i U, U ∈ 𝓝 (1:L) → ∀ᶠ x in l, ∃ a ∈ U, p i x a)
    {W : Set G} (hw : W ∈ 𝓝 1) :
    ∀ᶠ x in l, ∃ a : I → L, D.product a ∈ W ∧ ∀ i, p i x (a i) := by
  have h := (D.continuous ct).tendsto 1
  rw [map_one] at h
  have sub : D.product ⁻¹' W ∈ 𝓝 1 := h hw
  rw [nhds_pi,Filter.mem_pi] at sub
  obtain ⟨s,_,U,hU,sub⟩ := sub
  filter_upwards [eventually_all.mpr (fun i => near i (U i) (hU i))] with x hx
  choose a ha pa using hx
  exact ⟨a,sub (fun i _ => ha i),pa⟩

end
end ACSP.Detection.FactorFamily
