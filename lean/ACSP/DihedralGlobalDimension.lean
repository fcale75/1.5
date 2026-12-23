import ACSP.DihedralAxisComparison

/-! # Identifying sections and degree zero cohomology over the base field -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules)

def sectionsZero : Sections p L ⊤ →ₗ[k] sheafGroup p L 0 where
  toFun x := Ext.mk₀ (((wholeObject X).eval ((additiveSheaf X).obj L)).symm x)
  map_add' x y := by
    exact (congrArg Ext.mk₀ ((wholeObject X).inverse_add ((additiveSheaf X).obj L) x y)).trans
      (Ext.mk₀_add _ _)
  map_smul' a x := by
    let F := (additiveSheaf X).obj L
    let z := ((wholeObject X).eval F).symm x
    let f := (additiveSheaf X).map (scalarMap p L a)
    change Ext.mk₀ (((wholeObject X).eval F).symm (f.hom.app (.op ⊤) x)) =
      (Ext.mk₀ z).comp (Ext.mk₀ f) (add_zero 0)
    rw [Ext.mk₀_comp_mk₀]
    apply congrArg Ext.mk₀
    apply ((wholeObject X).eval F).injective
    rw [(wholeObject X).natural,Equiv.apply_symm_apply]
    exact congrArg (fun y : F.obj.obj (.op ⊤) => f.hom.app (.op ⊤) y)
      (((wholeObject X).eval F).apply_symm_apply x).symm

def sectionsEquiv : Sections p L ⊤ ≃ₗ[k] sheafGroup p L 0 :=
  LinearEquiv.ofBijective (sectionsZero p L)
    ((Ext.mk₀_bijective _ _).comp ((wholeObject X).eval ((additiveSheaf X).obj L)).symm.bijective)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
