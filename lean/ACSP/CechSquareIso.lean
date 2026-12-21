import ACSP.CechCompositeIso

/-! # A commutative square of maps and a line bundle on the target -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    {L : X.Modules} {N : Y.Modules} {f g : Y ⟶ X} {t : X ⟶ X}
    (D : Atlas X s o) (E : Atlas Y v w)
    (vanL : affineAcyclic L) (vanN : affineAcyclic N)

set_option maxHeartbeats 800000

open LocalFrameMap

def squareIso (e : f ≫ t = v ≫ g) (i : (pullback g).obj L ≅ N) :
    (pullback f).obj ((pullback t).obj L) ≅ (pullback v).obj N :=
  compositePull L e ≪≫ compositeIso rfl i (Iso.refl _)

theorem square_along (e : f ≫ t = v ≫ g) (i : (pullback g).obj L ≅ N) :
    pull t L ≫ (pushforward t).map (alongSection (squareIso e i)) ≫
      (combineImages t e).hom.app _ =
    alongSection i ≫ (pushforward g).map (pull v N) ≫
      (combineImages g (rfl : v ≫ g = v ≫ g)).hom.app _ := by
  have h : compositeIso e (Iso.refl ((pullback t).obj L)) (squareIso e i) =
      compositeIso rfl i (Iso.refl _) := by
    ext1
    simp [compositeIso,squareIso]
  have a := composite_along e (Iso.refl ((pullback t).obj L)) (squareIso e i)
  have b := composite_along (rfl : v ≫ g = v ≫ g) i (Iso.refl _)
  rw [h,along_refl] at a
  rw [along_refl] at b
  exact a.trans b.symm

end
end ACSP.Inversion.ProjectivePair.Cech
