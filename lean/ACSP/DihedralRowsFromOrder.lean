import ACSP.DihedralOrderGeometry

/-! # The two systems of divisors obtained by pullback along the rows -/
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
variable [StarRing O] {D : Type} [DivisionRing D] [StarRing D]
open Matrix
namespace OrderGeometry
variable {V P Q a} (H : V.OrderGeometry P a) (inc : OrderEmbedding O D)
    (F : V.Polarization P Q a)

def rows (t : pt ⟶ V.E) (two : t*t = 1)
    (symm : P.pullClass P (inverseMap V.E) a = a) :
    EllipticRows (H.picard inc F) where
  origin v := P.pullClass Q (V.row v).toMul.left a
  translate v := P.pullClass Q (V.row v).toMul.left (P.pullClass P (rightTranslate t).left a)
  even_origin v := by
    have := V.row_hom
    change Q.pullClass Q (inverseMap V.X) _ = _
    rw [pull_inverse,symm]
  even_translate v := by
    have := V.row_hom
    change Q.pullClass Q (inverseMap V.X) _ = _
    rw [pull_inverse,pull_two P t two,symm]
  degree_one v i j := by
    change inc.inc (F.mat (P.pullClass Q (V.row v).toMul.left a) i j) = _
    rw [F.mat_row H.faith H.sep H.rosati]
    exact (map_mul inc.inc (star (v i)) (v j)).trans
      (congrArg (fun x => x * inc.inc (v j)) (inc.conj _))
  same_degree v := by
    change inc.inc.mapMatrix (F.mat (P.pullClass Q (V.row v).toMul.left
      (P.pullClass P (rightTranslate t).left a))) =
      inc.inc.mapMatrix (F.mat (P.pullClass Q (V.row v).toMul.left a))
    rw [F.mat_translated_row H.faith H.sep H.curve]

end OrderGeometry
end CurvePower
end
end ACSP.Arithmetic.Dihedral
