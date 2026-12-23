import ACSP.DihedralFirstStabilizer
import ACSP.DihedralCurveOperators

/-! # The theta group of a line bundle on the elliptic product -/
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

def moves : Motions G.X.hom (pt ⟶ G.X) where
  move z := (rightTranslate z).left
  over z := Over.w (rightTranslate z)
  one := congrArg (fun f : G.X ⟶ G.X => f.left) translate_one
  mul x y := congrArg (fun f : G.X ⟶ G.X => f.left) (translate_mul x y)

abbrev BundleGroup (b : C) := Motions.Pair G.moves (G.Q.rep b)

def bundleTranslations (b : C) : G.Translations b (G.BundleGroup b) where
  ext := G.moves.extension (Over.w (1 : pt ⟶ G.X)) (G.Q.line b)
  image z := (G.Q.pull_iff G.Q _ b b).trans (G.moves.projection_image _ z)
  op := Motions.Pair.firstAction (G.first b)
  scalar := Motions.Pair.firstAction_scalar (G.first b)

end ProductModel
end
end ACSP.Arithmetic.Dihedral
