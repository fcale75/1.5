import ACSP.CechFiberRatio

/-! # Composition of pullback isomorphisms over different schemes -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}

set_option maxHeartbeats 800000

def compositePull (L : X.Modules) (e : g ≫ f = h) :
    (pullback g).obj ((pullback f).obj L) ≅ (pullback h).obj L :=
  ((conjugateIsoEquiv
    ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction h)).symm (combineImages f e)).symm.app L

def compositeIso (e : g ≫ f = h) (i : (pullback f).obj L ≅ M)
    (j : (pullback g).obj M ≅ N) : (pullback h).obj L ≅ N :=
  (compositePull L e).symm ≪≫ (pullback g).mapIso i ≪≫ j

theorem composite_along (e : g ≫ f = h) (i : (pullback f).obj L ≅ M)
    (j : (pullback g).obj M ≅ N) :
    alongSection i ≫ (pushforward f).map (alongSection j) ≫ (combineImages f e).hom.app N =
      alongSection (compositeIso e i j) := by
  let d := (pullback g).mapIso i ≪≫ j
  have unit : (pull f L ≫ (pushforward f).map (pull g ((pullback f).obj L))) ≫
      (combineImages f e).hom.app ((pullback g).obj ((pullback f).obj L)) =
      pull h L ≫ (pushforward h).map (compositePull L e).inv := by
    have w := unit_conjugateEquiv_symm
      ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g))
      (pullbackPushforwardAdjunction h) (combineImages f e).hom L
    rw [Adjunction.comp_unit_app] at w
    exact w
  have nat : (pushforward f).map ((pushforward g).map d.hom) ≫
      (combineImages f e).hom.app _ = (combineImages f e).hom.app _ ≫
        (pushforward h).map d.hom := (combineImages f e).hom.naturality d.hom
  have pre : i.hom ≫ alongSection j = pull g _ ≫ (pushforward g).map d.hom := by
    rw [← PointImage.along_pre,alongSection,Adjunction.homEquiv_unit]
  have hi : alongSection i = pull f _ ≫ (pushforward f).map i.hom :=
    (pullbackPushforwardAdjunction f).homEquiv_unit _ _ _
  rw [hi,Category.assoc,← Category.assoc ((pushforward f).map _),
    ← Functor.map_comp,pre,Functor.map_comp,Category.assoc,nat,← Category.assoc,
    ← Category.assoc,unit,Category.assoc,← Functor.map_comp]
  rw [alongSection,Adjunction.homEquiv_unit]
  rfl

theorem along_refl (L : X.Modules) (f : Y ⟶ X) :
    alongSection (Iso.refl ((pullback f).obj L)) = pull f L := by
  rw [alongSection,Adjunction.homEquiv_unit,Iso.refl_hom,(pushforward f).map_id]
  exact Category.comp_id (pull f L)

end
end ACSP.Inversion.ProjectivePair.Cech
