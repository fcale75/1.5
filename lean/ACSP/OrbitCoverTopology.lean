import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-! Give the covering group the topology induced by its projection
and the orbit of a single vector, viewed as a discrete set. -/
namespace ACSP.Cover
open Filter Topology
noncomputable section
variable {G H X k : Type} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Field k] [AddCommGroup X] [Module k X]

theorem orbit_topology (p : G →* H) (T : G →* (X ≃ₗ[k] X)) (x : X)
    (span : ∀ [TopologicalSpace G], Continuous p → IsLocallyConstant (fun g => T g x) →
      ∀ y, IsLocallyConstant (fun g => T g y))
    (lift : ∀ᶠ h in 𝓝 (1:H), ∃ g, p g = h ∧ T g x = x) :
    ∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ Continuous p ∧ IsOpenMap p ∧
      ∀ y, IsLocallyConstant (fun g => T g y) := by
  let _ : TopologicalSpace X := ⊥
  let _ : DiscreteTopology X := discreteTopology_bot X
  let j : G → H × X := fun g => (p g,T g x)
  let τ := TopologicalSpace.induced j inferInstance
  let _ : TopologicalSpace G := τ
  have cj : Continuous j := continuous_induced_dom
  have cp : Continuous p := cj.fst
  have lc := span cp ((IsLocallyConstant.iff_continuous _).mpr cj.snd)
  refine ⟨τ,?_,cp,?_,lc⟩
  · refine { continuous_mul := ?_, continuous_inv := ?_ }
    · apply continuous_induced_rng.mpr
      apply Continuous.prodMk
      · change Continuous (fun u : G × G => p (u.1*u.2))
        simp only [map_mul]
        exact (cp.comp continuous_fst).mul (cp.comp continuous_snd)
      · apply IsLocallyConstant.continuous
        rw [IsLocallyConstant.iff_eventually_eq]
        intro u
        filter_upwards [((lc x).comp_continuous (continuous_snd (X := G))).eventually_eq u,
          ((lc (T u.2 x)).comp_continuous continuous_fst).eventually_eq u] with v e d
        change T v.2 x = T u.2 x at e
        rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,e]
        exact d
    · apply continuous_induced_rng.mpr
      apply Continuous.prodMk
      · change Continuous (fun u : G => p u⁻¹)
        simp only [map_inv]
        exact cp.inv
      · apply IsLocallyConstant.continuous
        rw [IsLocallyConstant.iff_eventually_eq]
        intro u
        filter_upwards [(lc (T u⁻¹ x)).eventually_eq u] with v e

        apply (T v).injective
        rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,e,← LinearEquiv.mul_apply,
          ← map_mul,mul_inv_cancel]
  intro U hU
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨g,hg,rfl⟩
  have c : Continuous (fun h : H => (h,T g x)) := continuous_id.prodMk continuous_const
  have near : Tendsto (fun h => (p g)⁻¹*h) (𝓝 (p g)) (𝓝 1) := by
    have c' : Continuous fun h => (p g)⁻¹*h := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using c'.tendsto (p g)
  filter_upwards [(c.tendsto (p g)).eventually (hW.eventually_mem hg),near.eventually lift]
    with h hw e
  obtain ⟨u,hu,fix⟩ := e
  have proj : p (g*u) = h := by rw [map_mul,hu,mul_inv_cancel_left]
  refine ⟨g*u,?_,proj⟩
  change (p (g*u),T (g*u) x) ∈ W
  rwa [proj,map_mul,LinearEquiv.mul_apply,fix]

end
end ACSP.Cover
