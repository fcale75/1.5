import ACSP.SheafEulerDimension

/-! # Invariance of the cohomology dimensions under isomorphism of sheaves -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
noncomputable section
attribute [local instance] hasExtForEuler
variable {X : Scheme.{0}} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {M N : X.Modules} (n : ℕ)

def cohomologyMap (f : M ⟶ N) : sheafGroup p M n →ₗ[k] sheafGroup p N n where
  toFun x := (show higherExt M n from x).comp (Ext.mk₀ ((additiveSheaf X).map f)) (add_zero n)
  map_add' x y := Ext.add_comp (show higherExt M n from x) (show higherExt M n from y)
    (Ext.mk₀ ((additiveSheaf X).map f)) (add_zero n)
  map_smul' := by
    intro a x
    change higherExt M n at x
    change (higherScalar p M n a x).comp (Ext.mk₀ ((additiveSheaf X).map f)) (add_zero n) =
      higherScalar p N n a ((show higherExt M n from x).comp
        (Ext.mk₀ ((additiveSheaf X).map f)) (add_zero n))
    unfold higherScalar
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀,Ext.mk₀_comp_mk₀,← Functor.map_comp,scalar_commutes,
      Functor.map_comp]

theorem cohomologyMap_inverse (e : M ≅ N) (x : sheafGroup p M n) :
    cohomologyMap p n e.inv (cohomologyMap p n e.hom x) = x := by
  change ((show higherExt M n from x).comp (Ext.mk₀ ((additiveSheaf X).map e.hom))
    (add_zero n)).comp (Ext.mk₀ ((additiveSheaf X).map e.inv)) (add_zero n) =
    (show higherExt M n from x)
  rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,← Functor.map_comp,
    e.hom_inv_id,CategoryTheory.Functor.map_id,Ext.comp_mk₀_id]

def cohomologyIso (e : M ≅ N) : sheafGroup p M n ≃ₗ[k] sheafGroup p N n :=
  LinearEquiv.ofLinearMap (cohomologyMap p n e.hom) (cohomologyMap p n e.inv)
    (LinearMap.ext (cohomologyMap_inverse p n e.symm)) (LinearMap.ext (cohomologyMap_inverse p n e))

def coherentEuler (g : ℕ) (L : X.Modules) : ℤ :=
  ∑ j ∈ Finset.range (g+1), (-1 : ℤ)^j * (dimension p L j : ℤ)

theorem coherentEuler_iso (g : ℕ) (e : M ≅ N) :
    coherentEuler p g M = coherentEuler p g N := by
  apply Finset.sum_congr rfl
  intro j _
  rw [dimension,(cohomologyIso p j e).finrank_eq]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
