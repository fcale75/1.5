import ACSP.RationalFrameValue

/-! # The point test for restriction to a geometric fiber

The section i inserts the first coordinate. Identify i*L with M.
The map on the direct image is induced by this identification. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

variable {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    (B : BasisAtZero p M D)

structure FiberInclusion (π : Y ⟶ X) (L : Y.Modules) (M : X.Modules) where
  i : X ⟶ Y
  sec : i ≫ π = 𝟙 X
  e : (Scheme.Modules.pullback i).obj L ≅ M

namespace FiberInclusion
variable {π : Y ⟶ X} (a : FiberInclusion π L M)

def eval : (Scheme.Modules.pushforward π).obj L ⟶ M := evalOnImage a.sec a.e

theorem test (line : LineBundle L) (frame : LocalFrameMap.FrameOn M (region D {o}) B.τ)
    (u : term p ((Scheme.Modules.pushforward π).obj L) D {o}) :
    rowAtOrigin B a.eval u = 0 ↔
      ¬ GeneratesNear L (a.i B.basePoint) (U := π ⁻¹ᵁ region D {o}) u := by
  have h := (B.nonzero_iff frame (onSections p a.eval _ u)).trans
    (evalOnImage_near a.sec a.e line B.basePoint B.inside u)
  exact (not_not.symm.trans (not_congr h))

end FiberInclusion
end
end ACSP.Inversion.ProjectivePair.Cech
