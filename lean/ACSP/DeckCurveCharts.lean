import ACSP.DeckCurveDivisor
import ACSP.CurveChartExtension

/-! # The section filtration from two charts of the cubic -/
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

abbrev curveCharts :=
  OriginChart C.hom (fun x => (c (.ofAdd x)).left) (R a)

include reps in
theorem sections_of_charts (charts : curveCharts c R a) :
    ∃ D : Pole.CoordinateSections k (powers (C := C) R a),
      ∀ n, 0 < n → ∀ x s, D.val n x s = 0 ↔
        ¬ GeneratesNear (R (n • a)) (curvePoint c x) s := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨⟨A⟩,⟨T⟩⟩ := curve_frames c R a reps
  let E := fun n : ℕ => R (n • a)
  let r := fun x : Points k => (c (.ofAdd x)).left
  have H₁ : OriginChart C.hom r (E 1) := by
    unfold E
    rw [one_smul]
    exact charts
  obtain ⟨u,hu⟩ := H₁.exists_section (A 1)
  let D : SectionPowers C.hom r E := ⟨A,T,u,H₁.zero_locus (A 1) hu⟩
  have simple := H₁.simple_zero (A 1) hu
  obtain ⟨s,t,hx,hy⟩ := H₁.coordinate_sections D hu
  have data : D.WeierstrassData :=
    ⟨simple,D.span_from_xy simple s t hx hy,⟨s,hx⟩,⟨t,hy⟩⟩
  exact ⟨D.filtration data,fun n _ x s => D.filtration_zero data n x s⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
