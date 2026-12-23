import ACSP.FiberIsoComposition

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

variable {W : Scheme.{0}} {O : W.Modules} {u : W ⟶ X} {v : Z ⟶ W} {w : T ⟶ W}

/-- Evaluate a commuting square of lifts on any test scheme. -/
theorem atPoint_square (e : g ≫ f = v ≫ u)
    (i : (pullback f).obj L ≅ M) (j : (pullback g).obj M ≅ N)
    (a : (pullback u).obj L ≅ O) (b : (pullback v).obj O ≅ N)
    (eq : chain e (alongSection i) (alongSection j) =
      chain (rfl : v ≫ u = v ≫ u) (alongSection a) (alongSection b))
    (fy : y ≫ f = x) (gz : z ≫ g = y) (uw : w ≫ u = x) (vz : z ≫ v = w) :
    atPoint fy i ≪≫ atPoint gz j = atPoint uw a ≪≫ atPoint vz b := by
  have h : compositeIso e i j = compositeIso (rfl : v ≫ u = v ≫ u) a b := by
    apply along_injective
    change alongSection _ = alongSection _
    rw [← composite_along,← composite_along]
    exact eq
  have c : z ≫ v ≫ u = x := by rw [← Category.assoc,vz,uw]
  rw [← atPoint_comp e gz c fy,← atPoint_comp rfl vz c uw,h]

/-- The canonical identification of L(x) with the fiber at y of f*L. -/
def identify (L : X.Modules) (e : y ≫ f = x) :
    (pullback x).obj L ≅ (pullback y).obj ((pullback f).obj L) :=
  atPoint e (Iso.refl _)

theorem identify_comp (L : X.Modules) (a : g ≫ f = h) (b : z ≫ g = y) (c : z ≫ h = x)
    (d : y ≫ f = x) :
    identify L d ≪≫ atPoint b (compositePull L a) = identify L c := by
  unfold identify
  rw [← atPoint_comp a b c d,FirstSpace.compositePull_refl]

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
