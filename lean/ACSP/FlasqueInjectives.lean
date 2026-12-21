import ACSP.CechAffineShift
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Restriction maps for injective sheaves

Both forgetful functors to presheaves of sets have left adjoints
preserving monomorphisms. On the lattice of opens every arrow is
monic, so injectivity extends every section.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section

variable {X : TopCat.{0}}

theorem restriction_onto (P : (Opens X)ᵒᵖ ⥤ Type) (inj : Injective P)
    {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) : Function.Surjective (P.map f) := by
  intro v
  let a : yoneda.obj V.unop ⟶ P := yonedaEquiv.symm v
  let b := Injective.factorThru a (yoneda.map f.unop)
  refine ⟨yonedaEquiv b,?_⟩
  rw [yonedaEquiv_naturality',show yoneda.map f.unop ≫ b = a from
    Injective.comp_factorThru _ _]
  exact yonedaEquiv.apply_symm_apply v

theorem injective_flasque (P : TopCat.Sheaf AddCommGrpCat.{0} X) [inj : Injective P] :
    TopCat.Sheaf.IsFlasque P := by
  have J := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  have I := J.map_injective P inj
  let A := Adjunction.whiskerRight (Opens X)ᵒᵖ AddCommGrpCat.adj
  have mono : ((Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj
      AddCommGrpCat.free).PreservesMonomorphisms := by
    constructor
    intro B C f hf
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro U
    exact AddCommGrpCat.free.map_mono (f.app U)
  have E := A.map_injective _ I
  constructor
  intro U V f
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  exact restriction_onto _ E f

theorem free_mono (R : (Opens X)ᵒᵖ ⥤ RingCat.{0}) :
    (PresheafOfModules.free R).PreservesMonomorphisms := by
  constructor
  intro B C f hf
  apply PresheafOfModules.mono_of_injective
  intro U
  have h := (CategoryTheory.mono_iff_injective (f.app U)).mp
    ((NatTrans.mono_iff_mono_app f).mp hf U)
  exact Finsupp.mapDomain_injective (M := R.obj U) h

theorem injective_module_flasque {Y : Scheme.{0}} (M : Y.Modules) [Injective M] :
    TopCat.Presheaf.IsFlasque M.presheaf := by
  let R := Y.ringCatSheaf.obj
  let A := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf) (𝟙 R)
  have I := A.map_injective M (show Injective M from inferInstance)
  have := free_mono (X := Y) R
  have E := (PresheafOfModules.freeAdjunction R).map_injective _ I
  constructor
  intro U V f
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  exact restriction_onto (X := Y) _ E f

end
end ACSP.Inversion.ProjectivePair.Cech
