import ACSP.CubicSecondChart
import ACSP.DeckCurveSymmetry

/-! # The two charts and the origin line on the elliptic group scheme -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
set_option maxHeartbeats 1500000


def groupCharts (H : CubicAffine C.hom (fun x : Points k => (c (.ofAdd x)).left)) : CubicCharts C.hom (fun x : Points k => (c (.ofAdd x)).left) := by
  let Q : Points k := .some 0 0 (finite_zero k)
  let u := c (.ofAdd Q)
  let t := rightTranslate u
  have inv : IsIso (inverseMap C) :=
    ⟨inverseMap C,inverseMap_twice C,inverseMap_twice C⟩
  have tr : IsIso t.left := by
    refine ⟨(rightTranslate u⁻¹).left,?_,?_⟩
    · change (rightTranslate u ≫ rightTranslate u⁻¹).left = _
      rw [← translate_mul,mul_inv_cancel,translate_one]
      rfl
    · change (rightTranslate u⁻¹ ≫ rightTranslate u).left = _
      rw [← translate_mul,inv_mul_cancel,translate_one]
      rfl
  refine H.charts (inverseMap C ≫ t.left) ?_ ?_
  · rw [Category.assoc,Over.w,inverseMap_over]
  intro z
  rw [← Category.assoc]
  change ((c (.ofAdd z) ≫ (𝟙 C)⁻¹) ≫ rightTranslate (c (.ofAdd Q))).left = _
  rw [GrpObj.comp_inv,Category.comp_id,translate_point,← map_inv,← map_mul]
  change (c (.ofAdd (-z + Q))).left = (c (.ofAdd (Q-z))).left
  rw [sub_eq_add_neg,add_comm]

variable [IsAlgClosed k] [IsProper C.hom]

omit [CharP k 2] in
theorem group_closed_points (z : C.left) (hz : IsClosed ({z} : Set C.left)) :
    ∃ x : Points k, origin (c (.ofAdd x)).left = z := by
  let t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C :=
    Over.homMk (pointOfClosedPoint C.hom z hz) (pointOfClosedPoint_comp C.hom z hz)
  obtain ⟨x,hx⟩ := c.surjective t
  refine ⟨x.toAdd,?_⟩
  change origin (c x).left = z
  rw [hx]
  exact pointOfClosedPoint_apply C.hom z hz _

theorem group_origin_line (H : CubicAffine C.hom (fun x : Points k => (c (.ofAdd x)).left)) :
    ∃ L : C.left.Modules, Nonempty (OriginChart C.hom (fun x : Points k => (c (.ofAdd x)).left) L) := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  exact (groupCharts c H).line (group_closed_points c)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
