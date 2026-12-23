import ACSP.DihedralCurveRows

/-! # Realizing the Picard classes on the power before taking cohomology -/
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
    (d : AbelianInvariants k) [IsAlgClosed k]


structure RowData (R : EllipticRows B) (d : AbelianInvariants k) where
  V : CurvePower k O (Fin 3 ⊕ Fin m)
  one : d.dim V.E = 1
  A : Type
  [add : AddCommGroup A]
  P : PicardSystem V.E.left A
  Q : PicardSystem V.X.left C
  S : PicardProducts V.E
  a : A
  principal : d.principal (X := V.E) (P.rep a)
  sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a
  t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V.E
  origin : ∀ v, R.origin v = P.pullClass Q (V.row v).toMul.left a
  translate : ∀ v, R.translate v =
    P.pullClass Q (V.row v).toMul.left (P.pullClass P (rightTranslate t).left a)
  classes : ∀ f b, Q.pullClass Q (V.matrix f).left b = B.pull f b

namespace RowData
variable {R d} (G : RowData R d)
attribute [instance] add

def system : MatrixSystem B G.Q (OddCohomology.identity_rat (X := G.V.X)) where
  act f := (G.V.matrix f).left
  over f := Over.w (G.V.matrix f)
  fixed f := congrArg Over.Hom.left (G.V.matrix_fixed f)
  one := congrArg Over.Hom.left G.V.matrix_one
  mul f g := congrArg Over.Hom.left (G.V.matrix_times f g)
  classes := G.classes

end RowData
end
end ACSP.Arithmetic.Dihedral
