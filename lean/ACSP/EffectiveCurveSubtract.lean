import ACSP.EffectiveCurveMove
import ACSP.EffectiveCurveZeros

/-! # Subtract a point by translating a zero to the origin and dividing there -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {A : Type} [AddCommGroup A] (P : PicardSystem C.left A)
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace Divisor

variable {a : A} (H : curveCharts c P.rep a)

include H in
theorem subtract {b : A} (hb : effective c P b) (ne : b ≠ 0) :
    ∃ x, effective c P (b - tr c P x a) := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨s,y,hy⟩ := hb
  obtain ⟨x,hx⟩ := has_zero c P ne s
  obtain ⟨t,ht⟩ := move c P b s x
  have zero : valAt c P (tr c P x b) 0 t = 0 := by
    by_contra bad
    exact (ht 0).mp bad (by rwa [zero_add])
  have nz := (ht (y-x)).mpr (by rwa [sub_add_cancel])
  let D := frames c P a
  obtain ⟨u,hu⟩ := H.exists_section D
  have T := P.product (tr c P x b - a) a
  rw [sub_add_cancel] at T
  obtain ⟨w,hw⟩ := (PointFrames.divide_global (frames c P (tr c P x b - a)) D
    (frames c P (tr c P x b)) T u (H.zero_locus D hu) (H.simple_zero D hu) t).mp zero
  have e : effective c P (tr c P x b - a) :=
    ⟨w,y-x,((product_ne c P T w u (y-x)).mp (by rw [hw]; exact nz)).1⟩
  have g := translate c P (-x) e
  rw [map_sub,cancel] at g
  exact ⟨-x,g⟩

include H in
theorem no_inverse (x : Points k) : ¬ effective c P (-tr c P x a) := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  intro e
  have g := translate c P (-x) e
  rw [map_neg,cancel] at g
  obtain ⟨u,hu⟩ := H.exists_section (frames c P a)
  have zero := H.zero_locus (frames c P a) hu
  let y : Points k := .some 0 0 (finite_zero k)
  exact negative c P (u := u) y 0 (zero.2 y (by simp [y])) zero.1 g

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
