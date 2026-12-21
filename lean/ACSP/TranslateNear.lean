import ACSP.ComponentAction
import ACSP.ComponentComparison

/-!
# Reading one translate on nearby rational points

Fix a point x in the completion. Approximate the translating
element by a rational element γ. Local constancy of the original
character suffices to read its value on γ⁻¹zγ for every rational
point z sufficiently close to x.
-/
namespace ACSP.Levels
open Kernel Filter Topology
variable {E A Γ k : Type} [Group E] [Group A] [Group Γ] [Field k]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace A] [IsTopologicalGroup A]
    {p : E →* A} {j : Γ →* E} {U : OpenSubgroup A}

omit [IsTopologicalGroup E] [IsTopologicalGroup A] in
theorem near_nonempty (ct : Continuous p) (dense : DenseRange j) (x : pre p U) :
    (comap (atLevel j (pre p U)) (𝓝 x)).NeBot := by
  have h := dense_atLevel (U := pre p U) dense (U.isOpen.preimage ct : IsOpen (pre p U : Set E))
  apply comap_neBot_iff.mpr
  intro S hS
  obtain ⟨_,hy,z,rfl⟩ := mem_closure_iff_nhds.mp (h x) _ hS
  exact ⟨z,hy⟩

theorem translate_near (ct : Continuous p) (dense : DenseRange j)
    (F : V (pre p U) k) {a : A} (g : E) (e : p g = a)
    (x y : pre p U) (conj : y.val = g⁻¹ * x.val * g) :
    ∀ᶠ z in comap (atLevel j (pre p U)) (𝓝 x),
      ∃ γ : Γ, a⁻¹ * p (j γ) ∈ U ∧
        ∃ u : (pre p U).comap j, u.val = γ⁻¹ * z.val * γ ∧
          F.val (atLevel j (pre p U) u) = F.val y := by
  have tr : Continuous fun h : E => a⁻¹ * p h := continuous_const.mul ct
  have c : Continuous fun h : E => h⁻¹ * x.val * h :=
    (continuous_id.inv.mul continuous_const).mul continuous_id
  have coset : ∀ᶠ h in 𝓝 g, a⁻¹ * p h ∈ U :=
    (tr.tendsto _).eventually (U.isOpen.eventually_mem (by simp [e]))
  have val := (c.tendsto g).eventually (conj ▸ constant_near ct F y :
    ∀ᶠ w in 𝓝 (g⁻¹ * x.val * g), ∃ hw : w ∈ pre p U, F.val ⟨w,hw⟩ = F.val y)
  obtain ⟨_,⟨hc,⟨hm,he⟩⟩,γ,rfl⟩ := mem_closure_iff_nhds.mp
    (dense g) _ (coset.and val)
  let b : pre p U := ⟨(j γ)⁻¹ * x.val * j γ,hm⟩
  have c' : Continuous fun z : pre p U => (j γ)⁻¹ * z.val * j γ :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have near : ∀ᶠ z in 𝓝 x, ∃ h : (j γ)⁻¹ * z.val * j γ ∈ pre p U,
      F.val ⟨_,h⟩ = F.val b := (c'.tendsto x).eventually (constant_near ct F b)
  filter_upwards [tendsto_comap.eventually near] with z hz
  obtain ⟨mem,eq⟩ := hz
  change (j γ)⁻¹ * j z.val * j γ ∈ pre p U at mem
  have h : j (γ⁻¹ * z.val * γ) ∈ pre p U := by rwa [map_mul,map_mul,map_inv]
  refine ⟨γ,hc,⟨_,h⟩,rfl,?_⟩
  have same : atLevel j (pre p U) ⟨_,h⟩ = ⟨_,mem⟩ :=
    Subtype.ext (by change j (γ⁻¹ * z.val * γ) = _; rw [map_mul,map_mul,map_inv])
  rw [same]
  exact eq.trans he

end ACSP.Levels
