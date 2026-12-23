import ACSP.DihedralMatrixCube

/-! # The endomorphism order of the curve and the matrix action on its power -/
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

structure OrderGeometry where
  curve : PicardProducts V.E
  power : PicardProducts V.X
  [geom : GeometricallyIntegral V.X.hom]
  faith : Function.Injective V.endo
  full : ∀ f : V.E ⟶ V.E, IsMonHom f → ∃ b, V.endo b = f
  sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a
  rosati : ∀ (b : O) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V.E),
    P.pullClass P (V.endo b).left (changeAt P x a) = changeAt P (x ≫ V.endo (star b)) a

namespace OrderGeometry
variable {V P Q a} (H : V.OrderGeometry P a) (inc : OrderEmbedding O D)
    (F : V.Polarization P Q a)

def picard (H : V.OrderGeometry P a) (inc : OrderEmbedding O D)
    (F : V.Polarization P Q a) : PicardAction inc I C where
  polar := inc.inc.mapMatrix.toAddMonoidHom.comp (F.additive H.faith H.sep H.curve)
  inv := Q.pullClass Q (inverseMap V.X)
  negate b hz := by
    apply F.negate H.power b
    ext i j
    apply inc.inj
    change inc.inc (F.mat b i j) = inc.inc 0
    rw [map_zero]
    exact congrArg (fun x : Matrix I I D => x i j) hz
  pull g := Q.pullClass Q (V.matrix g).left
  identity b := by rw [V.matrix_one,Over.id_left,Q.pull_id]
  minus := V.minus_pull Q
  comm g b := by
    have := V.matrix_hom
    exact pull_inverse Q Q (V.matrix g) b
  adjoint g b := by
    have star_eq : inc.inc.mapMatrix gᴴ = (inc.inc.mapMatrix g)ᴴ := by
      ext i j
      exact inc.conj _
    change inc.inc.mapMatrix (F.mat (Q.pullClass Q (V.matrix g).left b)) =
      _ * inc.inc.mapMatrix (F.mat b) * _
    rw [F.mat_pull H.faith H.sep H.curve H.rosati,map_mul,map_mul,star_eq]
  cube := by
    have := H.geom
    exact V.matrix_cube Q H.power

end OrderGeometry
end CurvePower
end
end ACSP.Arithmetic.Dihedral
