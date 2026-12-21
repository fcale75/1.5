import ACSP.CechSquareTransition
import ACSP.PointImageEvaluation

/-! # Evaluating on a common fiber before and after a pullback square -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X Y Z : Scheme.{0}} {x : Z ⟶ X} {y : Z ⟶ Y} {d : Y ⟶ X}
    {f : X ⟶ X} {g : Y ⟶ Y} {L : X.Modules} {M : Y.Modules} {T : Z.Modules}
set_option maxHeartbeats 1000000

theorem point_unit (b : L ⟶ (pushforward x).obj T) (e : x ≫ f = x) :
    chain e (pull f L) (PointImage.value b e) = b := by
  unfold chain
  rw [← Category.assoc,PointImage.value_unit,Category.assoc,PointImage.act,
    Iso.inv_hom_id_app,Category.comp_id]

def onPoint (h : y ≫ d = x) (i : (pullback d).obj L ≅ M) :
    (pullback y).obj M ≅ (pullback x).obj L :=
  (pullback y).mapIso i.symm ≪≫ compositePull L h

theorem point_restrict (h : y ≫ d = x) (i : (pullback d).obj L ≅ M) :
    chain h (alongSection i) (alongSection (onPoint h i)) = pull x L := by
  have eq : compositeIso h i (onPoint h i) = Iso.refl _ := by
    ext1
    simp [compositeIso,onPoint]
  exact (composite_along h i (onPoint h i)).trans (by rw [eq,along_refl])

theorem point_square (h : y ≫ d = x) (i : (pullback d).obj L ≅ M)
    (sq : d ≫ f = g ≫ d) (a : x ≫ f = x) (b : y ≫ g = y) :
    chain h (alongSection (squareIso sq i))
      (PointImage.value (alongSection (onPoint h i)) b) =
        PointImage.value (pull x L) a := by
  have c : y ≫ g ≫ d = x := by rw [← Category.assoc,b,h]
  apply chain_injective L a
  change chain a (pull f L) (chain h _ _) = chain a (pull f L) _
  rw [← chain_assoc sq h c a,unit_square,chain_assoc rfl b c h,
    point_unit,point_restrict,point_unit]

theorem point_map (h : y ≫ d = x) (i : (pullback d).obj L ≅ M)
    (sq : d ≫ f = g ≫ d) (a : x ≫ f = x) (b : y ≫ g = y) :
    alongSection (squareIso sq i) ≫ (pushforward d).map
      (PointImage.value (alongSection (onPoint h i)) b) =
        PointImage.value (pull x L) a ≫ (combineImages d h).inv.app _ := by
  apply (cancel_mono ((combineImages d h).hom.app _)).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
  exact point_square h i sq a b

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain
