import ACSP.EffectiveCurveSection
import ACSP.LineFramePullValue

/-! # Translating a section transports its entire zero set -/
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

abbrev tr (x : Points k) := P.pullClass P (rightTranslate (c (.ofAdd x))).left

omit [CharP k 2] [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left] [IsAlgClosed k] in
theorem cancel (x : Points k) (b : A) : tr c P (-x) (tr c P x b) = b := by
  unfold tr
  rw [← P.pull_comp P P,← Over.comp_left,← translate_mul,← map_mul,
    ← ofAdd_add,neg_add_cancel,ofAdd_zero,map_one,translate_one]
  exact P.pull_id b

omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem pull_values (f : C.left ⟶ C.left) (σ : Points k → Points k)
    (h : ∀ y, points c y ≫ f = points c (σ y)) (b : A) (s : Cech.Sections C.hom (P.rep b) ⊤) :
    ∃ t : Cech.Sections C.hom (P.rep (P.pullClass P f b)) ⊤,
      ∀ y, valAt c P (P.pullClass P f b) y t ≠ 0 ↔ valAt c P b (σ y) s ≠ 0 := by
  let i := P.comparison P f b
  let B := frames c P b
  let D := frames c P (P.pullClass P f b)
  let t := LocalFrameMap.pullSection f (P.rep b) ⊤ s
  refine ⟨i.hom.app ⊤ t,fun y => ?_⟩
  have e := D.ev_iso (B.pulled f σ h) i y (U := ⊤) trivial t
  have g := B.ev_pull f σ h y (U := ⊤) trivial s
  change (B.pulled f σ h).ev y (U := ⊤) trivial t = valAt c P b (σ y) s at g
  rw [g] at e
  exact (iff_of_eq (congrArg (· ≠ 0) e)).trans (mul_ne_zero_iff.trans (and_iff_left (Units.ne_zero _)))

omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem move (b : A) (s : Cech.Sections C.hom (P.rep b) ⊤) (x : Points k) :
    ∃ t : Cech.Sections C.hom (P.rep (tr c P x b)) ⊤,
      ∀ y, valAt c P (tr c P x b) y t ≠ 0 ↔ valAt c P b (y+x) s ≠ 0 := by
  let f := (rightTranslate (c (.ofAdd x))).left
  let σ := fun y => y+x
  have h (y : Points k) : points c y ≫ f = points c (σ y) := by
    change (c (.ofAdd y) ≫ rightTranslate (c (.ofAdd x))).left = _
    rw [translate_point,← map_mul]
    rfl
  exact pull_values c P f σ h b s

omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem translate {b : A} (x : Points k) (hb : effective c P b) : effective c P (tr c P x b) := by
  obtain ⟨s,y,hy⟩ := hb
  obtain ⟨t,ht⟩ := move c P b s x
  exact ⟨t,y-x,(ht _).mpr (by rwa [sub_add_cancel])⟩

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
