import ACSP.CubicGroupChart
import ACSP.CubicOriginLine

/-! # Selecting the class of the origin among Picard representatives

The section and the transition function are constructed before
choosing the representative. They transport along any isomorphism. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}} {U : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : HamiltonCurve.Points k → (Spec (CommRingCat.of k) ⟶ X)}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve

def OriginChart.transport {L N : X.Modules} (B : OriginChart p c L) (i : L ≅ N) :
    OriginChart p c N where
  A := B.A
  off := B.off
  on := B.on
  xCoord := B.xCoord
  yCoord := B.yCoord
  affine := B.affine
  W := B.W
  aff := B.aff
  mem := B.mem
  t := B.t
  w := B.w
  gen := B.gen
  cubic := B.cubic
  zeroT := B.zeroT
  zeroW := B.zeroW
  change := B.change
  a := i.hom.app B.A B.a
  frameA := frame_iso i B.frameA
  B := B.B
  near := B.near
  small := B.small
  e := i.hom.app B.B B.e
  frameB := frame_iso i B.frameB
  transition := by
    rw [← LocalFrameMap.naturality,← LocalFrameMap.naturality,B.transition,
      Scheme.Modules.Hom.app_smul]

end
end ACSP.Inversion.ProjectivePair.Cech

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

variable [IsAlgClosed k] [IsProper C.hom]
    {H : Type} [AddCommGroup H] (R : H → C.left.Modules)
    (all : ∀ L : C.left.Modules, locallyFreeOne L → ∃ a, Nonempty (L ≅ R a))

include all in
omit [AddCommGroup H] in
theorem origin_class (A : CubicAffine C.hom (fun x : Points k => (c (.ofAdd x)).left)) :
    ∃ a : H, Nonempty (curveCharts c R a) := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨L,⟨B⟩⟩ := group_origin_line c A
  obtain ⟨a,⟨i⟩⟩ := all L (B.pointFrames (fun x => Over.w (c (.ofAdd x))) (group_closed_points c)).free
  exact ⟨a,⟨B.transport i⟩⟩

variable [AlgebraicGeometry.IsIntegral C.left]
    {invC : H →+ H} {δ : H → (Points k →+ H)}
    (reps : PicardRepresentatives c R invC δ)

include all reps in
theorem origin_sections (A : CubicAffine C.hom (fun x : Points k => (c (.ofAdd x)).left)) :
    ∃ a : H, invC a = a ∧ Nonempty (curveCharts c R a) ∧
      ∃ D : Pole.CoordinateSections k (powers (C := C) R a),
      ∀ n, 0 < n → ∀ x s, D.val n x s = 0 ↔
        ¬ GeneratesNear (R (n • a)) (curvePoint c x) s := by
  obtain ⟨a,⟨B⟩⟩ := origin_class c R all A
  exact ⟨a,curve_symmetric c R a reps B,⟨B⟩,sections_of_charts c R a reps B⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
