import ACSP.DeckCurveCharts
import ACSP.CurveChartSymmetry

/-! # The class of the origin is fixed by inversion -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Pole
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (B : C.left.Modules) (P : Points k → C.left.Modules)
set_option maxHeartbeats 2000000

variable {H : Type} [AddCommGroup H] (R : H → C.left.Modules) (a : H)


variable [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
    {invC : H →+ H} {δ : H → (Points k →+ H)}
    (reps : PicardRepresentatives c R invC δ)

include reps in
theorem curve_symmetric (charts : curveCharts c R a) : invC a = a := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  let r := fun x : Points k => (c (.ofAdd x)).left
  obtain ⟨⟨A⟩,_⟩ := curve_frames c R a reps
  let frame : PointFrames C.hom r (R a) := by
    have b : PointFrames C.hom r (R ((1 : ℕ) • a)) := A 1
    rw [one_smul] at b
    exact b
  let shift := fun x : Points k => (rightTranslate (c (.ofAdd x))).left
  have move (x z : Points k) : r z ≫ shift x = r (z+x) := by
    change (c (.ofAdd z) ≫ rightTranslate (c (.ofAdd x))).left = _
    rw [translate_point,← map_mul]
    rfl
  have inv (z : Points k) : r z ≫ inverseMap C = r (-z) := by
    change (c (.ofAdd z) ≫ (𝟙 C)⁻¹).left = _
    rw [GrpObj.comp_inv,Category.comp_id,← map_inv]
    rfl
  obtain ⟨e⟩ := charts.symmetric frame (inverseMap C) inv shift move
  exact reps.faithful _ _ ⟨(reps.inverse a).some.symm ≪≫ e⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
