import ACSP.ShiftRepeatedChange
import ACSP.ShiftRatioIdentity
import ACSP.ThetaInfinitesimal
import ACSP.ThetaUniversalCommutator

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : LocalFrameMap.locallyFreeOne C.L)
local notation "R₂" => D.R ⊗[k] D.R
local notation "orig" => productMap D.origin D.origin
local notation "van" => C.scalarAcyclic line D.R
local notation "van₂" => C.scalarAcyclic line (R₂)
local notation "pt" => Subtype.val (universal D)
set_option maxHeartbeats 4000000



variable (t : Lift C D line) {B : Type} [CommRing B] [Algebra k B]
    (o : B →ₐ[k] k) (l : affineAcyclic (C.scalarLine B)) (x y : D.R →ₐ[k] B)
local notation "π₁" => (includeLeft : D.R →ₐ[k] R₂)
local notation "π₂" => (includeRight : D.R →ₐ[k] R₂)

abbrev specialized := C.shiftAt D.origin o van l pt t x

theorem specialized_iso : IsIso (specialized C D line t o l x).lift :=
  C.shiftMap_iso o l _ _

theorem specialized_over : (specialized C D line t o l x).overRing
    (C.fromScalars o l) (C.fromScalars o l) (AlgHom.id k B) :=
  C.shiftMap_over o l _ _

variable [IsCommMonObj C.overSpace]

theorem specialized_comm :
    (specialized C D line t o l x).f ≫ (specialized C D line t o l y).f =
    (specialized C D line t o l y).f ≫ (specialized C D line t o l x).f := by
  have e : C.shift o l (change x ≫ pt) ≫ C.shift o l (change y ≫ pt) =
      C.shift o l (change y ≫ pt) ≫ C.shift o l (change x ≫ pt) := by
    rw [shift_mul,shift_mul,_root_.mul_comm (change x ≫ pt)]
  exact congrArg Over.Hom.left e

theorem specialized_ratio {z : (R₂)ˣ} (hz : Ratio C D line t z) :
    (specialized C D line t o l x).HasRatio (C.fromScalars o l) (specialized C D line t o l y)
      (specialized_comm C D line t o l x y) (Units.map (productMap x y).toMonoidHom z) := by
  let m := productMap x y
  have h₁ := C.shiftAt_square D.origin orig o van van₂ l π₁ m x pt t
    (Algebra.TensorProduct.productMap_left x y)
  have h₂ := C.shiftAt_square D.origin orig o van van₂ l π₂ m y pt t
    (Algebra.TensorProduct.productMap_right x y)
  exact Map.ratio_change m (C.along_scalars orig o van₂ l m)
    (compositePull C.L (C.along_fst m)) rfl h₁ h₂ hz _

end
end ACSP.Inversion.UniversalShift
