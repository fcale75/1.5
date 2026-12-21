import ACSP.CechSquareTransition

/-! # The two maps of cohomology for a translated inclusion and a level change -/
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

variable [CharP k 2] {v₀ : Y ⟶ Y} {w₀ : Y} (E₀ : Atlas Y v₀ w₀)

include e in
theorem first_transition (hf : f ≫ p = q) (hg : g ≫ p = q)
    (ha : a ≫ p = p) (hc : c ≫ q = q)
    (vb : affineAcyclic ((pullback b).obj L))
    (vv : affineAcyclic ((pullback v).obj N)) (vd : affineAcyclic ((pullback d).obj N))
    (x : firstCohomology p D ((pullback t).obj L)) :
    pullFirstOver hf D E₀ vd (alongSection (squareIso r i))
      (pullFirstOver ha D D vb (bundleTransition L et) x) =
    pullFirstOver hc E₀ E₀ vd (bundleTransition N ev)
      (pullFirstOver hg D E₀ vv (alongSection (squareIso w i)) x) := by
  have hm : (c ≫ g) ≫ p = q := by rw [Category.assoc,hg,hc]
  rw [pullFirstOver_comp D D E₀ ha hf hm e vb vd,
    pullFirstOver_comp D E₀ E₀ hg hc hm rfl vv vd]
  exact congrArg (fun a => pullFirstOver hm D E₀ vd a x) (transition e w r et ev i)

end BundleChain

end
end ACSP.Inversion.ProjectivePair.Cech
