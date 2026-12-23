import ACSP.ThetaComparisonSeparation
import ACSP.PolarPullbackDegree
import ACSP.PrincipalMapIso
import ACSP.SquareZeroOddLift

/-! # An odd isogeny to a principally polarized variety separates tangent points -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index OddCohomology

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem DualVariety.class_pow (z : pt ⟶ D.B) (n : ℕ) :
    D.cl (z^n) = n • D.cl z := by
  obtain ⟨w,rfl⟩ := D.points.surjective z
  rw [← map_pow,cl,cl,D.points.symm_apply_apply,D.points.symm_apply_apply,
    toAdd_pow,map_nsmul]

theorem DualVariety.polar_multiple (a : A) (n : ℕ) :
    D.polar (n • a) = ((𝟙 X)^n) ≫ D.polar a := by
  apply proper_ext
  intro x
  apply D.cl_injective
  rw [← Category.assoc,comp_pow,Category.comp_id,pow_comp,D.class_pow,
    D.polar_eval,D.polar_eval,map_nsmul,smul_sub]

include S in
theorem DualVariety.pull_symmetric_multiple [IsCommMonObj X]
    (a : A) (sym : P.pullClass P (inverseMap X) a = a) (n : ℕ) :
    P.pullClass P ((𝟙 X)^n).left a = n^2 • a := by
  let cube := S.universal.faces P S.double S.triple
  exact (P.values S.double S.triple cube a).symmetric_class P.faithful
    (P.pullbacks S.double S.triple cube a) ((P.pull_iff P _ a a).mp sym) n

end
end ACSP.Polarization
