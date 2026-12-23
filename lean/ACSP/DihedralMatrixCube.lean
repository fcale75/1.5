import ACSP.DihedralOuterProduct

/-! # The cube law and inversion on the pullbacks by matrices -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
open scoped Matrix.Module
namespace CurvePower
variable {O I : Type} [Ring O] [Fintype I] [DecidableEq I]
    [IsAlgClosed k] (V : CurvePower k O I)
attribute [local instance] commutative
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (P : PicardSystem V.E.left A) (Q : PicardSystem V.X.left C) (a : A)
attribute [local instance] PicardProducts.c PicardProducts.a

omit [DecidableEq I] in
theorem matrix_cube [GeometricallyIntegral V.X.hom] (T : PicardProducts V.X) (b : C) :
    CubeLaw (fun f : Multiplicative (Matrix I I O) =>
      Q.pullClass Q (V.matrix f.toAdd).left b) := by
  constructor
  · rw [toAdd_one,V.matrix_zero,Q.at_one]
  intro x y z
  simp only [toAdd_mul,V.matrix_add]
  exact Q.cube_law Q T.double T.triple (T.universal.geometric_faces Q T.double T.triple)
    b _ _ _

omit [DecidableEq I] in
theorem minus_pull (g : Matrix I I O) (b : C) :
    Q.pullClass Q (V.matrix (-g)).left b =
    Q.pullClass Q (V.matrix g).left (Q.pullClass Q (inverseMap V.X) b) := by
  rw [← Q.pull_comp Q Q,inverseMap,← Over.comp_left,GrpObj.comp_inv,Category.comp_id,
    V.matrix_neg]

end CurvePower
end
end ACSP.Arithmetic.Dihedral
