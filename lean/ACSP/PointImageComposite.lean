import ACSP.PointImageRestriction

/-! # Restricting an isomorphism to a fixed point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Z : Scheme.{0}} {z : Z ⟶ X} {f g h : X ⟶ X} {L : X.Modules}
    {N : Z.Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable {P : X.Modules} {Q : Z.Modules}

theorem along_post (i : (pullback z).obj L ≅ N) (j : N ≅ Q) :
    alongSection (i ≪≫ j) = alongSection i ≫ (pushforward z).map j.hom :=
  (pullbackPushforwardAdjunction z).homEquiv_naturality_right i.hom j.hom

theorem along_pre (i : L ≅ P) (j : (pullback z).obj P ≅ N) :
    alongSection ((pullback z).mapIso i ≪≫ j) = i.hom ≫ alongSection j :=
  (pullbackPushforwardAdjunction z).homEquiv_naturality_left i.hom j.hom

theorem value_along (v : z ≫ f = z) (i : (pullback z).obj L ≅ N) :
    value (alongSection i) v = alongSection (fiberIso L v ≪≫ i) := by
  rw [along_post,← value_restriction]
  apply ((pullbackPushforwardAdjunction f).homEquiv L _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  change LocalFrameMap.pull f L ≫ _ = LocalFrameMap.pull f L ≫ _
  rw [value_unit,Functor.map_comp,← Category.assoc,value_unit,Category.assoc]
  have nat : act v ((pullback z).obj L) ≫ (pushforward f).map ((pushforward z).map i.hom) =
      (pushforward z).map i.hom ≫ act v N := ((combineImages f v).inv.naturality i.hom).symm
  rw [nat,← Category.assoc]
  unfold alongSection
  rw [Adjunction.homEquiv_unit]

def restrictIso (v : z ≫ f = z) (i : (pullback f).obj L ≅ P) (j : (pullback z).obj P ≅ N) :
    (pullback z).obj L ≅ N :=
  (fiberIso L v).symm ≪≫ (pullback z).mapIso i ≪≫ j

theorem restrict_commutes (v : z ≫ f = z) (i : (pullback f).obj L ≅ P)
    (j : (pullback z).obj P ≅ N) :
    alongSection i ≫ (pushforward f).map (alongSection j) =
      alongSection (restrictIso v i j) ≫ act v N := by
  rw [← value_unit,value_along]
  have eq : fiberIso L v ≪≫ restrictIso v i j = (pullback z).mapIso i ≪≫ j := by
    ext1
    simp only [restrictIso,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  rw [eq,along_pre,Functor.map_comp,← Category.assoc]
  unfold alongSection
  rw [Adjunction.homEquiv_unit]

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

