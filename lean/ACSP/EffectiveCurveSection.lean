import ACSP.EffectiveDivisorSum
import ACSP.DeckCurveCharts
import ACSP.DeckClassCharacter
import ACSP.LineFrameNear
import ACSP.LineFrameIsoClass
import ACSP.CubicChartInvolution

/-! # Effective classes on the cubic and multiplication of their sections -/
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

abbrev points (x : Points k) := (c (.ofAdd x)).left

def frames (b : A) : PointFrames C.hom (points c) (P.rep b) := by
  choose W mem t ht using P.line b
  refine ⟨fun x => Over.w (c (.ofAdd x)),fun x => ⟨_,mem _,t _,ht _⟩,?_,P.line b⟩
  intro z hz
  let u : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C :=
    Over.homMk (pointOfClosedPoint C.hom z hz) (pointOfClosedPoint_comp C.hom z hz)
  obtain ⟨x,hx⟩ := c.surjective u
  refine ⟨x.toAdd,?_⟩
  change origin (c x).left = z
  rw [hx]
  exact pointOfClosedPoint_apply C.hom z hz _

abbrev valAt (b : A) (x : Points k) := (frames c P b).ev x (U := ⊤) trivial

def effective (b : A) : Prop :=
  ∃ s : Cech.Sections C.hom (P.rep b) ⊤, ∃ x, valAt c P b x s ≠ 0

omit [CharP k 2] in
theorem common_point {b d : A} {s : Cech.Sections C.hom (P.rep b) ⊤}
    {t : Cech.Sections C.hom (P.rep d) ⊤} {x y : Points k}
    (hs : valAt c P b x s ≠ 0) (ht : valAt c P d y t ≠ 0) :
    ∃ z, valAt c P b z s ≠ 0 ∧ valAt c P d z t ≠ 0 := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨U,i,h,f⟩ := ((frames c P b).ev_ne x (U := ⊤) trivial s).mp hs
  obtain ⟨V,j,l,g⟩ := ((frames c P d).ev_ne y (U := ⊤) trivial t).mp ht
  have ne : ((U : Set C.left) ∩ (V : Set C.left)).Nonempty :=
    nonempty_preirreducible_inter U.isOpen V.isOpen ⟨_,h⟩ ⟨_,l⟩
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints ne (U.isOpen.inter V.isOpen).isLocallyClosed
  obtain ⟨w,rfl⟩ := (frames c P b).cover z cl
  exact ⟨w,((frames c P b).ev_ne w (U := ⊤) trivial s).mpr ⟨U,i,hz.1,f⟩,
    ((frames c P d).ev_ne w (U := ⊤) trivial t).mpr ⟨V,j,hz.2,g⟩⟩

omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem product_ne {b d e : A} (T : TensorPairing (P.rep b) (P.rep d) (P.rep e))
    (s : Cech.Sections C.hom (P.rep b) ⊤) (t : Cech.Sections C.hom (P.rep d) ⊤) (x : Points k) :
    valAt c P e x (T.mul ⊤ s t) ≠ 0 ↔ valAt c P b x s ≠ 0 ∧ valAt c P d x t ≠ 0 := by
  unfold valAt
  rw [(frames c P e).ev_tensor (frames c P b) (frames c P d) T x (U := ⊤) trivial s t]
  rw [mul_ne_zero_iff,and_iff_left (Units.ne_zero _),mul_ne_zero_iff]

omit [CharP k 2] in
theorem add {b d : A} (hb : effective c P b) (hd : effective c P d) : effective c P (b+d) := by
  obtain ⟨s,x,hx⟩ := hb
  obtain ⟨t,y,hy⟩ := hd
  obtain ⟨z,hz⟩ := common_point c P hx hy
  exact ⟨_,z,(product_ne c P (P.product b d) s t z).mpr hz⟩

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
