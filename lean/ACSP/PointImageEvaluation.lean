import ACSP.PointImageAction

/-! # Pulling evaluation at a fixed point to all powers

The map at a new level is adjoint to evaluation followed by
the canonical identification of the two direct images.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Z : Scheme.{0}} {z : Z ⟶ X} {f g h : X ⟶ X} {L : X.Modules}
    {N : Z.Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable (b : L ⟶ (pushforward z).obj N)

def value (v : z ≫ f = z) : (pullback f).obj L ⟶ (pushforward z).obj N :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (b ≫ act v N)

theorem value_unit (v : z ≫ f = z) :
    LocalFrameMap.pull f L ≫ (pushforward f).map (value b v) = b ≫ act v N := by
  let H := pullbackPushforwardAdjunction f
  have eq := (H.homEquiv _ _).apply_symm_apply (b ≫ act v N)
  rw [Adjunction.homEquiv_unit] at eq
  exact eq

theorem transition (d : g ≫ f = h) (u : z ≫ g = z) (v : z ≫ f = z) (w : z ≫ h = z) :
    bundleTransition L d ≫ (pushforward g).map (value b w) = value b v ≫ act u N := by
  apply overComp_injective L d
  have nat : (pushforward f).map ((pushforward g).map (value b w)) ≫
      (combineImages f d).hom.app ((pushforward z).obj N) =
      (combineImages f d).hom.app ((pullback h).obj L) ≫ (pushforward h).map (value b w) :=
    (combineImages f d).hom.naturality (value b w)
  change overComp d (LocalFrameMap.pull f L) _ = overComp d (LocalFrameMap.pull f L) _
  trans overComp d (LocalFrameMap.pull f L) (bundleTransition L d) ≫
    (pushforward h).map (value b w)
  · unfold overComp
    rw [Functor.map_comp,Category.assoc,nat,Category.assoc,Category.assoc]
  rw [transition_unit,value_unit,← act_comp d u v w]
  unfold overComp
  rw [Functor.map_comp,Category.assoc,← Category.assoc (LocalFrameMap.pull f L),
    value_unit,Category.assoc]

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

