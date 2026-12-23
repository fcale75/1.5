import ACSP.ShiftPairingEvaluation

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

variable [IsCommMonObj C.overSpace] [CharP k 2] [AlgebraicGeometry.IsIntegral C.X]
    [IsProper C.p] [FiniteDimensional k B]

include o l in
theorem specialized_origin {z : (R₂)ˣ} (hz : Ratio C D line t z) :
    productMap ((Algebra.ofId k B).comp D.origin) y z.val = 1 := by
  let zero := (Algebra.ofId k B).comp D.origin
  have he : change zero ≫ pt = (1 : base k B ⟶ C.overSpace) :=
    congrArg Subtype.val ((universal_pull D zero).trans (origin_pull D B))
  have one : (specialized C D line t o l zero).f = 𝟙 _ := by
    change (C.shift o l (change zero ≫ pt)).left = _
    rw [he,shift_one]
    rfl
  have bij : Function.Bijective (C.fromScalars o l).sections :=
    (C.scalarProduct o (LinearEquiv.refl k C.H1) line l
      (show (η[C.overSpace]).left ≫ C.p = 𝟙 _ from Over.w _)).bijective
  have : IsIso (specialized C D line t o l zero).lift := specialized_iso C D line t o l zero
  have : IsIso (specialized C D line t o l y).lift := specialized_iso C D line t o l y
  exact Map.ratio_identity (C.line_after_change line B) bij _ _ one
    (specialized_over C D line t o l y) (specialized_ratio C D line t o l zero y hz)

/-- The test is on the bundle maps themselves, including over nonreduced algebras. -/
theorem specialized_square {z : (R₂)ˣ} (hz : Ratio C D line t z)
    (e : productMap x y z.val = productMap ((Algebra.ofId k B).comp D.origin) y z.val) :
    Map.square (specialized C D line t o l y) (specialized C D line t o l x)
      (specialized C D line t o l x) (specialized C D line t o l y) := by
  have h := specialized_ratio C D line t o l x y hz
  refine ⟨specialized_comm C D line t o l x y,?_⟩
  unfold Map.HasRatio at h
  have a : (Units.map (productMap x y).toMonoidHom z).val = 1 :=
    e.trans (specialized_origin C D line t o l y hz)
  have b : (C.fromScalars o l).multiply 1 = 𝟙 _ := by
    ext U v
    rw [Coefficients.app,map_one,one_smul]
    rfl
  rw [a,b,Category.id_comp] at h
  exact h

end
end ACSP.Inversion.UniversalShift
