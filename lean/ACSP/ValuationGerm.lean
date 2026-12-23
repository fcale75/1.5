import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.FunctionField
import ACSP.CechRestrictions

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {p : X ⟶ Spec (CommRingCat.of k)}

theorem germ_comp {x : X} (f : X.presheaf.stalk x ⟶ X.functionField)
    (e : Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X))
    (U : X.Opens) [Nonempty U] (hx : x ∈ U) :
    X.presheaf.germ U x hx ≫ f = X.germToFunctionField U := by
  have hg : genericPoint X ∈ U :=
    (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr ⟨x,trivial,hx⟩
  have h : Spec.map f ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem (genericPoint X) hg := by
    rw [← cancel_mono U.ι,Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι,e]
  apply Spec.map_injective
  rw [Spec.map_comp,← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,← Category.assoc,h]
  exact U.fromSpecStalkOfMem_toSpecΓ _ _

theorem center_of_lift (V : ValuationSubring X.functionField)
    (l : Spec (CommRingCat.of V) ⟶ X)
    (e : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l =
      X.fromSpecStalk (genericPoint X)) :
    ∃ x : X, ∃ a : X.presheaf.stalk x ⟶ CommRingCat.of V, IsLocalHom a.hom ∧
      ∀ (U : X.Opens) [Nonempty U] (hx : x ∈ U),
        X.presheaf.germ U x hx ≫ a ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
          X.germToFunctionField U := by
  refine ⟨_,Scheme.stalkClosedPointTo l,inferInstance,fun U _ hx => germ_comp _ ?_ U hx⟩
  rw [Spec.map_comp,Category.assoc,Scheme.Spec_stalkClosedPointTo_fromSpecStalk,e]

end
end ACSP.Polarization.Finiteness
