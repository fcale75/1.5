import ACSP.SchwartzResidueTensor
import ACSP.WeilParameter

/-! # Descent through a cover whose kernel acts by signs -/
namespace ACSP.Weil.LatticeTest
open TensorProduct
noncomputable section
variable {R k X G H : Type} [CommRing R] [Field k] [TopologicalSpace X]
    [Algebra R k] (sur : Function.Surjective (algebraMap R k))
    [Group G] [Group H] (π : G →* LatticeTest R X ≃ₗ[R] LatticeTest R X)

def induced (g : G) : Schwartz k X ≃ₗ[k] Schwartz k X :=
  (residueEquiv sur).symm.trans
    ((LinearEquiv.baseChange R k _ _ (π g)).trans (residueEquiv sur))

theorem induced_apply (g : G) (f : LatticeTest R X) :
    induced sur π g (residueMap R k X f) = residueMap R k X (π g f) := by
  rw [← residueEquiv_one sur f]
  unfold induced
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
  change residueEquiv sur ((1:k) ⊗ₜ[R] π g f) = _
  exact residueEquiv_one sur _

def action : G →* Schwartz k X ≃ₗ[k] Schwartz k X where
  toFun := induced sur π
  map_one' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨f,rfl⟩ := residue_onto sur x
    rw [induced_apply,map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨f,rfl⟩ := residue_onto sur x
    rw [LinearEquiv.mul_apply,induced_apply,induced_apply,induced_apply,map_mul]
    rfl

include sur in
theorem descend [CharP k 2] (p : G →* H) (onto : Function.Surjective p)
    (sign : ∀ g, p g = 1 → ∀ f, π g f = f ∨ π g f = -f) :
    ∃ ω : H →* Schwartz k X ≃ₗ[k] Schwartz k X,
      ∀ g f, ω (p g) (residueMap R k X f) = residueMap R k X (π g f) := by
  have ker : p.ker ≤ (action sur π).ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearEquiv.ext
    intro x
    obtain ⟨f,rfl⟩ := residue_onto sur x
    change induced sur π g _ = residueMap R k X f
    rw [induced_apply]
    rcases sign g hg f with eq | eq
    · rw [eq]
    rw [eq,map_neg]
    exact Subtype.ext (funext fun _ => CharTwo.neg_eq _)
  refine ⟨p.liftOfRightInverseAux _ (Function.rightInverse_surjInv onto) (action sur π) ker,?_⟩
  intro g f
  rw [MonoidHom.liftOfRightInverseAux_comp_apply]
  exact induced_apply sur π g f

end
end ACSP.Weil.LatticeTest
