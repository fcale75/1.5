import ACSP.CechBundleChain

/-! # Composing two pullback squares agrees with the transition isomorphisms -/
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

namespace BundleChain
open LocalFrameMap
variable {h : Y ⟶ X} {a b : X ⟶ X} {c d : Y ⟶ Y}
    (e : f ≫ a = c ≫ g) (w : g ≫ t = v ≫ h) (r : f ≫ b = d ≫ h)
    (et : a ≫ t = b) (ev : c ≫ v = d) (i : (pullback h).obj L ≅ N)

theorem unit_step (L : X.Modules) (et : a ≫ t = b) :
    chain et (pull t L) (bundleTransition L et) = pull b L :=
  transition_unit L et

theorem unit_square (w : g ≫ t = v ≫ h) (i : (pullback h).obj L ≅ N) :
    chain w (pull t L) (alongSection (squareIso w i)) =
    chain (rfl : v ≫ h = v ≫ h) (alongSection i) (pull v N) :=
  square_along w i

theorem transition :
    chain e (bundleTransition L et) (alongSection (squareIso r i)) =
    chain (rfl : c ≫ g = c ≫ g) (alongSection (squareIso w i)) (bundleTransition N ev) := by
  have n : c ≫ v ≫ h = d ≫ h := by rw [← Category.assoc,ev]
  have m : (c ≫ g) ≫ t = d ≫ h := by rw [Category.assoc,w,n]
  apply chain_injective L m
  change chain m (pull t L) _ = chain m (pull t L) _
  rw [← chain_assoc et e r m,unit_step,unit_square,
    ← chain_assoc w rfl n m,unit_square,chain_assoc rfl ev n rfl,unit_step]

end BundleChain

end
end ACSP.Inversion.ProjectivePair.Cech
