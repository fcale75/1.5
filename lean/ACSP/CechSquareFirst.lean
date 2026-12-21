import ACSP.CechSquareIso

/-! # Pullback on first cohomology around a commutative square -/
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
variable {u : Y ⟶ Y} [CharP k 2]

theorem square_first (e : f ≫ t = u ≫ g) (i : (pullback g).obj L ≅ N)
    (hf : f ≫ p = q) (hg : g ≫ p = q) (ht : t ≫ p = p) (hu : u ≫ q = q)
    (a : affineAcyclic ((pullback t).obj L)) (b : affineAcyclic ((pullback u).obj N))
    (x : firstCohomology p D L) :
    pullFirstOver hf D E b (alongSection (squareIso e i))
      (pullFirstOver ht D D a (pull t L) x) =
    pullFirstOver hu E E b (pull u N)
      (pullFirstOver hg D E vanN (alongSection i) x) := by
  have h : (u ≫ g) ≫ p = q := by rw [Category.assoc,hg,hu]
  rw [pullFirstOver_comp D D E ht hf h e a b,
    pullFirstOver_comp D E E hg hu h rfl vanN b,square_along e i]

end
end ACSP.Inversion.ProjectivePair.Cech
