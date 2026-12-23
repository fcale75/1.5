import ACSP.SnapperThree

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 240000

open CategoryTheory.Abelian CategoryTheory.Limits
variable {T : TopCat.{0}} [inst : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} T)]
    (F : TopCat.Sheaf AddCommGrpCat.{0} T)

def vanishes (U : Opens T) (n : ℕ) : Prop :=
  Subsingleton (Ext.{1} (openObject (X := T) U).A F n)

theorem vanish_union {U V : Opens T} {n : ℕ}
    (left : vanishes F U (n+1)) (right : vanishes F V (n+1))
    (both : vanishes F (U ⊓ V) n) : vanishes F (U ⊔ V) (n+1) := by
  let S := Opens.mayerVietorisSquare U V
  have mid := vanish_pair (openObject (X := T) U).A (openObject (X := T) V).A F (n+1) left right
  exact @vanish_three (TopCat.Sheaf AddCommGrpCat.{0} T) _ _ inst S.shortComplex S.shortComplex_shortExact F n both mid

end
end ACSP.Polarization.Snapper
