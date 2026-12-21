import ACSP.BorelMetaplectic

/-!
# The metaplectic kernel does not depend on rational coordinates

The same Borel cocycles on the adelic group split on either copy
of the rational group. Only the splitting cochain changes.
-/
namespace ACSP.Kernel
noncomputable section
variable {R S G : Type} [Group R] [Group S] [Group G] (ρ : R →* G) (e : S ≃* R)

theorem borel_in_coordinates [MeasurableSpace G] :
    borelCocycles (ρ.comp e.toMonoidHom) = borelCocycles ρ := by
  apply le_antisymm
  · rintro b ⟨m,l,r,c,u,h⟩
    refine ⟨m,l,r,c,u ∘ e.symm,fun x y => ?_⟩
    simpa only [Function.comp_apply,map_mul,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using h (e.symm x) (e.symm y)
  rintro b ⟨m,l,r,c,u,h⟩
  refine ⟨m,l,r,c,u ∘ e,fun x y => ?_⟩
  simpa only [Function.comp_apply,map_mul,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] using
    h (e x) (e y)

theorem order_in_coordinates [TopologicalSpace G] :
    Nat.card (MeasurableMeta (ρ.comp e.toMonoidHom)) = Nat.card (MeasurableMeta ρ) := by
  let _ : MeasurableSpace G := borel G
  change Nat.card (BorelKernel _) = Nat.card (BorelKernel ρ)
  unfold BorelKernel borelBoundaries
  rw [borel_in_coordinates]

end
end ACSP.Kernel
