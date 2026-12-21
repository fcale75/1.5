import ACSP.TowerProduct
import ACSP.KernelAllLevels

/-! # The product quotient at every commensurable level -/
namespace ACSP.Arithmetic
open Kernel OddTower
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {ρ : R →* G} {U : OpenSubgroup G}
    {V : Subgroup G} {ℓ : ℕ} [Fact ℓ.Prime]

theorem product_at_levels (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (χ : ℕ → Kernel.V (V.comap (p ρ U)) (ZMod ℓ))
    (sur : Function.Surjective ((OddTower.coordinates (p ρ U) V χ).comp (mixedCommutators (p ρ U)).subtype))
    (W : OpenSubgroup G) (cw : IsCompact (W : Set G)) :
    ∃ q : (congruence ρ W cw).ker →* Multiplicative (ℕ → ZMod ℓ),
      Continuous q ∧ Function.Surjective q := by
  let e := (kernel_at_levels ρ W U cw cp dense).some.trans (kernelEquiv ρ U cp)
  refine ⟨(OddTower.coordinates (p ρ U) V χ).comp e.toMulEquiv.toMonoidHom,
    (continuous_coordinates _ _ _).comp e.continuous,?_⟩
  intro a
  obtain ⟨x,hx⟩ := sur a
  refine ⟨e.symm x.val,?_⟩
  change OddTower.coordinates (p ρ U) V χ (e (e.symm x.val)) = a
  rw [e.apply_symm_apply]
  exact hx

end
end ACSP.Arithmetic

