import ACSP.ThetaOddQuotient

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

theorem DualVariety.translation_kernel (a : A) :
    translationKernel (P.rep a) (D.polar a) := by
  have := PrimeProduct.commutes X 2
  obtain ⟨j,close,hj⟩ := D.closed
  have classifies : Classifies S.universal.bundle P S.double (translationFamily P S.double a)
      (D.polar a ≫ j) := by
    apply S.universal.translation
    intro z
    rw [← D.polar_eval]
    obtain ⟨w,e⟩ := D.points.surjective (z ≫ D.polar a)
    rw [← e]
    exact ⟨(hj w.toAdd).some ≪≫ eqToIso (congrArg P.rep (D.cl_point w.toAdd).symm)⟩
  exact @translationKernel.of_classifies k _ X D.B _ _ A S.C _ S.c
    S.universal P S.double (D.polar a) _ j a _ classifies

end
end ACSP.Polarization
