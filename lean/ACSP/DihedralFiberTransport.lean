import ACSP.DihedralExactPoint
import ACSP.CechCompositeIso

/-! # The map of fibres induced by restriction to a pointed subscheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain FirstPull
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ Y}
    {d : Y ⟶ X} {f : X ⟶ X} {g : Y ⟶ Y}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem Y B)
    (rx : x ≫ p = 𝟙 _) (ry : y ≫ q = 𝟙 _)
    {a : A} {b : B} (h : y ≫ d = x)
    (i : (pullback d).obj (P.rep a) ≅ Q.rep b)

namespace PicardSystem

def compareFiber : P.fiberZero x ≅ Q.fiberZero y :=
  (P.fiberFrame rx a).symm ≪≫ compositeIso h i (Q.fiberFrame ry b)

def fiberMap : (pushforward x).obj (P.fiberZero x) ≅
    (pushforward d).obj ((pushforward y).obj (Q.fiberZero y)) :=
  (pushforward x).mapIso (P.compareFiber Q rx ry h i) ≪≫
    ((combineImages d h).app _).symm

theorem fiber_square :
    alongSection i ≫ (pushforward d).map (Q.evaluate ry b) =
      P.evaluate rx a ≫ (P.fiberMap Q rx ry h i).hom := by
  apply (cancel_mono ((combineImages d h).hom.app (Q.fiberZero y))).mp
  rw [Category.assoc,Category.assoc]
  change chain h (alongSection i) (alongSection (Q.fiberFrame ry b)) =
    P.evaluate rx a ≫ ((pushforward x).map (P.compareFiber Q rx ry h i).hom ≫
      (combineImages d h).inv.app _) ≫ _
  rw [Category.assoc,Iso.inv_hom_id_app,Category.comp_id,chain,composite_along]
  rw [evaluate,alongSection,alongSection,← Adjunction.homEquiv_naturality_right]
  simp [compareFiber]

end PicardSystem
end
end ACSP.Inversion.ProjectivePair.Cech
