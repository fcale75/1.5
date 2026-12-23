import ACSP.HurwitzScaleAway

/-! # Componentwise automorphisms of a restricted product -/
namespace ACSP.LocalGroups
open Filter Topology RestrictedProduct
noncomputable section
variable {ι : Type} (L : LocalGroups ι) (a : ∀ v, L.G v ≃ₜ* L.G v)
    (h : ∀ᶠ v in cofinite, ∀ x, a v x ∈ L.K v ↔ x ∈ L.K v)

include h in
theorem preserves_compacts :
    ∀ᶠ v in cofinite, Set.MapsTo (a v) (L.K v) (L.K v) :=
  h.mono fun _ e x => (e x).mpr

include h in
theorem inverse_compacts :
    ∀ᶠ v in cofinite, Set.MapsTo (a v).symm (L.K v) (L.K v) := by
  filter_upwards [h] with v e
  intro x hx
  exact (e _).mp (by rwa [ContinuousMulEquiv.apply_symm_apply])

def componentwise : L.H ≃ₜ* L.H where
  toFun := mapAlong L.G L.G (A₁ := fun v => (L.K v : Set (L.G v)))
    (A₂ := fun v => (L.K v : Set (L.G v))) id tendsto_id
    (fun v => a v) (preserves_compacts L a h)
  invFun := mapAlong L.G L.G (A₁ := fun v => (L.K v : Set (L.G v)))
    (A₂ := fun v => (L.K v : Set (L.G v))) id tendsto_id
    (fun v => (a v).symm) (inverse_compacts L a h)
  left_inv x := by apply RestrictedProduct.ext; intro v; exact (a v).symm_apply_apply (x v)
  right_inv x := by apply RestrictedProduct.ext; intro v; exact (a v).apply_symm_apply (x v)
  map_mul' x y := by apply RestrictedProduct.ext; intro v; exact map_mul (a v) (x v) (y v)
  continuous_toFun := mapAlong_continuous _ _ _ _ _ _ fun v => (a v).continuous
  continuous_invFun := mapAlong_continuous _ _ _ _ _ _ fun v => (a v).symm.continuous

theorem component_single (v : ι) (x : L.G v) :
    componentwise L a h ((L.factor v).incl x) = (L.factor v).incl (a v x) := by
  apply RestrictedProduct.ext
  intro w
  change a w ((L.factor w).proj ((L.factor v).incl x)) =
    (L.factor w).proj ((L.factor v).incl (a v x))
  by_cases e : w = v
  · subst w
    rw [(L.factor v).left,(L.factor v).left]
  rw [L.disjoint e,L.disjoint e,map_one]

end
end ACSP.LocalGroups
