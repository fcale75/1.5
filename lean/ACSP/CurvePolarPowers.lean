import ACSP.PrincipalDegreeOne

/-! # Polarizations of the tensor powers of a principal class -/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000
open MonObj Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index
open Arithmetic.Dihedral Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) (S : PicardProducts E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable [GeometricallyIntegral E.hom] (a : A)
  (sep : Function.Injective (fun x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E => changeAt P x a))
  {L : LinePredicates k} (R : PrincipalRR P a L.invariants.degree (L.invariants.dim E))

omit [IsCommMonObj E] in
include S sep in
theorem polar_power (n : ℕ) : R.polar (n • a) = (𝟙 E)^n := by
  apply proper_ext
  intro x
  rw [comp_pow,Category.comp_id]
  apply sep
  exact (R.translation (n • a) x).symm.trans ((map_nsmul (changeAt P x) n a).trans
    (change_power P S a x n).symm)

include S sep in
theorem polar_negative : R.polar (-a) = (𝟙 E)⁻¹ := by
  apply proper_ext
  intro x
  rw [GrpObj.comp_inv,Category.comp_id]
  apply sep
  have inv : changeAt P (x⁻¹) a = -changeAt P x a := by
    have h := change_mul P S a x⁻¹ x
    rw [inv_mul_cancel] at h
    have e := change_power P S a x 0
    rw [pow_zero,zero_smul] at e
    exact eq_neg_of_add_eq_zero_left (h.symm.trans e)
  exact (R.translation (-a) x).symm.trans ((map_neg (changeAt P x) a).trans inv.symm)

end
end ACSP.CurveDegree
