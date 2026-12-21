import ACSP.PointImageEvaluation

/-! # The evaluation map at every level is restriction along the point

When z is fixed by f, identify z*(f*L) with z*L by composing
the pullback adjunctions.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Z : Scheme.{0}} {z : Z ⟶ X} {f g h : X ⟶ X} {L : X.Modules}
    {N : Z.Modules}

set_option maxHeartbeats 800000

namespace PointImage

open LocalFrameMap

def fiberIso (L : X.Modules) (v : z ≫ f = z) :
    (pullback z).obj ((pullback f).obj L) ≅ (pullback z).obj L :=
  ((conjugateIsoEquiv
    ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction z))
    (pullbackPushforwardAdjunction z)).symm (combineImages f v)).symm.app L

theorem value_restriction (L : X.Modules) (v : z ≫ f = z) :
    value (pull z L) v = alongSection (fiberIso L v) := by
  let i := fiberIso L v
  have unit : (pull f L ≫ (pushforward f).map (pull z ((pullback f).obj L))) ≫
      (combineImages f v).hom.app ((pullback z).obj ((pullback f).obj L)) =
      pull z L ≫ (pushforward z).map i.inv := by
    have w := unit_conjugateEquiv_symm
      ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction z))
      (pullbackPushforwardAdjunction z) (combineImages f v).hom L
    rw [Adjunction.comp_unit_app] at w
    exact w
  have nat : (pushforward f).map ((pushforward z).map i.hom) ≫
      (combineImages f v).hom.app _ = (combineImages f v).hom.app _ ≫
        (pushforward z).map i.hom := (combineImages f v).hom.naturality i.hom
  apply ((pullbackPushforwardAdjunction f).homEquiv L _).injective
  unfold value alongSection
  rw [Equiv.apply_symm_apply,Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  apply (cancel_mono ((combineImages f v).hom.app ((pullback z).obj L))).mp
  change (pull z L ≫ (combineImages f v).inv.app _) ≫ _ =
    (pull f L ≫ (pushforward f).map (pull z _ ≫ (pushforward z).map i.hom)) ≫ _
  rw [Category.assoc,Iso.inv_hom_id_app,Category.comp_id,Functor.map_comp,
    Category.assoc,Category.assoc,nat,← Category.assoc,← Category.assoc,unit,
    Category.assoc,← Functor.map_comp,i.inv_hom_id,(pushforward z).map_id,Category.comp_id]

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

