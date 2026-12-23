import ACSP.DihedralSingleEnd

/-! # Pullbacks of the matrix maps and of translations on the elliptic product -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U : PullbackSpaces B k) (d : AbelianInvariants k)
namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "J" => Fin 3 ⊕ Fin m
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Y : Type} [AddCommGroup Y] {n : ℕ}
open scoped Matrix.Module
variable [Module O (Additive (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.E))]
variable {T : Type} [Group T] (H : G.Translations (n • R.bundle) T)

structure CohomologyMaps (H : G.Translations (n • R.bundle) T) where
  pull : ProjectivePull (k := k) G.X U.space
  linear : ∀ {a b : C} f (hf : B.pull f a = b),
    pull.over (G.matrixMap f) (U.pull f hf)
  theta : ∀ c, pull.over (rightTranslate (H.ext.q c)) (H.op c).toLinearMap

variable {G H}
def CurveAction.onPoints (L : G.CurveAction) (P : G.CohomologyMaps H) : G.PointAction H where
  pull := P.pull
  act := G.matrixMap
  mon := G.matrix_hom L.hom_row
  action := G.matrix_value L.single
  linear := P.linear
  theta := P.theta

end ProductModel
end
end ACSP.Arithmetic.Dihedral
