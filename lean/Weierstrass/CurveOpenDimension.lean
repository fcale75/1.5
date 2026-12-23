import ACSP.GroupChartDimension
import ACSP.WeierstrassGroupScheme
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.DedekindDomain.Basic

/-! # Dimension of a group containing the affine Weierstrass curve

A translate of a single nonempty open contains any given closed point.
Thus its local dimensions already determine the dimension of the group.
On the affine curve the coordinate ring is free of rank two over k[X].
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Order
noncomputable section
variable {k : Type} [Field k]

theorem affineCurve_dimension (W : WeierstrassCurve k) :
    ringKrullDim W.toAffine.CoordinateRing = 1 := by
  let R := W.toAffine.CoordinateRing
  have : Module.Finite (Polynomial k) R :=
    Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
  have : Ring.DimensionLEOne R := Ring.DimensionLEOne.of_isIntegral (Polynomial k) R
  have upper : Ring.KrullDimLE 1 R :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun _ hn hp => hp.isMaximal hn
  have lower : ¬ ringKrullDim R ≤ 0 := by
    intro h
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h
    exact Polynomial.not_isField k (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective (Polynomial k) R)
      Ring.KrullDimLE.isField_of_isDomain)
  rw [Ring.krullDimLE_iff] at upper
  exact le_antisymm upper (Order.succ_le_of_lt (lt_of_not_ge lower))

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [LocallyOfFiniteType X.hom]

theorem weierstrass_dimension (W : WeierstrassCurve k)
    (j : Spec (CommRingCat.of W.toAffine.CoordinateRing) ⟶ X.left)
    [IsOpenImmersion j] : krullDim X.left = 1 := by
  rw [Cech.group_open_dimension (X := X) j,krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _),
    krullDim_orderDual]
  exact affineCurve_dimension W

end
end ACSP.Inversion.ProjectivePair
