import ACSP.HurwitzScaleAdeles

/-! # The automorphism preserves every single local factor in both directions -/
namespace ACSP.LocalGroups
open Filter Topology RestrictedProduct
noncomputable section
variable {ι : Type} (L : LocalGroups ι) (a : ∀ v, L.G v ≃ₜ* L.G v)
    (h : ∀ᶠ v in cofinite, ∀ x, a v x ∈ L.K v ↔ x ∈ L.K v)
variable {P : Type} [Group P] [TopologicalSpace P] (q : L.Place P)

theorem component_chart (x : P) :
    componentwise L a h (q.factor.incl x) =
      q.factor.incl (q.chart.symm (a q.v (q.chart x))) := by
  change componentwise L a h ((L.factor q.v).incl (q.chart x)) =
    (L.factor q.v).incl (q.chart (q.chart.symm _))
  rw [component_single,ContinuousMulEquiv.apply_symm_apply]

theorem component_chart_inv (x : P) :
    (componentwise L a h).symm (q.factor.incl x) =
      q.factor.incl (q.chart.symm ((a q.v).symm (q.chart x))) := by
  apply (componentwise L a h).injective
  rw [ContinuousMulEquiv.apply_symm_apply,component_chart,
    ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.symm_apply_apply]

end
end ACSP.LocalGroups
