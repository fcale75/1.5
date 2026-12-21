import ACSP.CurveChartSection

/-! # Fibre bases given by the affine frame and the frame at infinity -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve
namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginChart p c L)


theorem on_affine (z : Points k) : origin (c z) ∈ H.A ↔ z ≠ 0 := by
  cases z with
  | zero => exact iff_of_false H.off (not_not.mpr rfl)
  | some x y h => exact iff_of_true (H.on x y h) (by simp)

variable (D : PointFrames p c L)

def chosen (z : Points k) : PointFrame L (origin (c z)) :=
  if h : z = 0 then ⟨H.B,h.symm ▸ H.near,H.e,H.frameB⟩
  else ⟨H.A,(H.on_affine z).mpr h,H.a,H.frameA⟩

def bases : PointFrames p c L := { D with frame := H.chosen }

theorem affine_one (z : Points k) (h : origin (c z) ∈ H.A) :
    (H.bases D).ev z h H.a = 1 := by
  have eq := (H.bases D).ev_basis z
  change (H.bases D).ev z (H.chosen z).mem (H.chosen z).t = 1 at eq
  unfold chosen at eq
  rw [dite_eq_right ((H.on_affine z).mp h)] at eq
  exact eq

theorem infinity_one : (H.bases D).ev 0 H.near H.e = 1 := by
  have eq := (H.bases D).ev_basis 0
  change (H.bases D).ev 0 (H.chosen 0).mem (H.chosen 0).t = 1 at eq
  unfold chosen at eq
  rw [dite_eq_left rfl] at eq
  exact eq

theorem coordinate (z y : Points k) (hy : origin (c y) ∈ (H.chosen z).dom) :
    ((H.bases D).coordinates z y).val * (H.bases D).ev y hy (H.chosen z).t = 1 := by
  unfold PointFrames.coordinates
  rw [dite_eq_left (show origin (c y) ∈ ((H.bases D).frame z).dom from hy)]
  exact Units.inv_mul _

theorem affine_coordinate (z y : Points k) (hz : z ≠ 0) (hy : origin (c y) ∈ H.A) :
    ((H.bases D).coordinates z y).val * (H.bases D).ev y hy H.a = 1 := by
  have e := H.coordinate D z y
  unfold chosen at e
  rw [dite_eq_right hz] at e
  exact e hy

theorem infinity_coordinate (y : Points k) (hy : origin (c y) ∈ H.B) :
    ((H.bases D).coordinates 0 y).val * (H.bases D).ev y hy H.e = 1 := by
  have e := H.coordinate D 0 y
  unfold chosen at e
  rw [dite_eq_left rfl] at e
  exact e hy

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
