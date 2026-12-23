import ACSP.UniversalPolarMap

/-! # Trivial translation kernel identifies the variety with its dual -/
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

theorem DualVariety.polar_kernel (a : A) {U : Over (Spec (CommRingCat.of k))} (x : U ⟶ X) :
    stabilizes P a x ↔ x ≫ D.polar a = 1 := by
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
  rw [ACSP.OriginDivisor.stabilizer_fibre S.universal P S.double a _ classifies x,← Category.assoc,
    ← Category.assoc,one_comp]
  have : Mono j := Over.mono_of_mono_left _
  exact cancel_mono j

theorem DualVariety.principal_iso (a : A) (pr : (invariants k).principal (X := X) (P.rep a)) :
    IsIso (D.polar a) := by
  have : Mono (D.polar a) := by
    constructor
    intro U x y e
    apply div_eq_one.mp
    apply pr.2 P a ⟨Iso.refl _⟩
    rw [D.polar_kernel,GrpObj.div_comp,e,div_self']
  have cl : IsClosedImmersion (D.polar a).left :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨proper_map _,inferInstance⟩
  have := onto D.dimension.symm (D.polar a)
  have := isIso_of_isClosedImmersion_of_surjective (D.polar a).left
  have : IsIso ((Over.forget _).map (D.polar a)) := inferInstanceAs (IsIso (D.polar a).left)
  exact isIso_of_reflects_iso _ (Over.forget _)

end
end ACSP.Polarization
