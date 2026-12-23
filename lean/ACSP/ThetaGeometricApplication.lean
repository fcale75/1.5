import ACSP.BundleRatioScalar
import ACSP.CartierPerfectTest

/-! # Applying the theta commutator theorem to the geometric construction -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace UniversalShift
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k]
set_option maxHeartbeats 5400000

theorem thetaPerfection.duality (perfect : thetaPerfection k) (P : PicardFunctor) :
    thetaDuality k := by
  intro _ C _ _ _ _ line Y _ φ _ ker D _ t e ratio
  have : IsProper C.overSpace.hom := inferInstanceAs (IsProper C.p)
  have : AlgebraicGeometry.IsIntegral C.overSpace.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral C.X)
  let A := D.R ⊗[k] D.R
  let o := productMap D.origin D.origin
  let h := C.scalarAcyclic line A
  let x := change (includeLeft : D.R →ₐ[k] A) ≫ (universal D).val
  let y := change (includeRight : D.R →ₐ[k] A) ≫ (universal D).val
  let r := C.shift o h x
  let s := C.shift o h y
  have comm : r ≫ s = s ≫ r := by
    unfold r s
    rw [shift_mul,shift_mul,_root_.mul_comm x y]
  have hc := Map.ratio_on_sections (C.fromScalars o h) (first C D line t)
    (UniversalShift.second C D line t) comm e ratio
  apply Cartier.distinct_of_surjective
  exact (perfect C.overSpace C.L line Y φ (ker.twist line P) D
    (C.overAlgebra o h).overSpace (C.fromBase o h).underlying
    (C.fromScalars o h).projection (C.pullback_square o h)
    r s (C.shift_first o h x) (C.shift_second o h x)
    (C.shift_first o h y) (C.shift_second o h y) comm
    (first C D line t).lift (UniversalShift.second C D line t).lift
    (onSquare_iso C D line t includeLeft) (onSquare_iso C D line t includeRight) e hc).2

end
end ACSP.Inversion
