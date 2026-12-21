import ACSP.CurveMapCover

/-! # Extending an additive map from one chart by translating the chart -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {U : Scheme.{0}}
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace CurveMap
open CategoryTheory.Limits Divisor

abbrev shift (x : Points k) := (rightTranslate (c (.ofAdd x))).left

omit [CharP k 2] [IsProper C.hom] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral C.left] in
theorem shifted (x y : Points k) : Divisor.points c x ≫ shift c y = Divisor.points c (x+y) := by
  change (c (.ofAdd x) ≫ rightTranslate (c (.ofAdd y))).left = _
  rw [translate_point,← map_mul]
  rfl

omit [CharP k 2] [IsProper C.hom] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral C.left] in
theorem inverse (x : Points k) : shift c x ≫ shift c (-x) = 𝟙 _ := by
  unfold shift
  rw [← Over.comp_left,← translate_mul,← map_mul,← ofAdd_add,add_neg_cancel,
    ofAdd_zero,map_one,translate_one]
  rfl

omit [CharP k 2] in
theorem extend (j g : U ⟶ C.left) [IsOpenImmersion j] (σ : Points k →+ Points k)
    (z : Points k) (t : Spec (CommRingCat.of k) ⟶ U) (e : t ≫ j = Divisor.points c z)
    (over : g ≫ C.hom = j ≫ C.hom)
    (act : ∀ (y : Spec (CommRingCat.of k) ⟶ U) x, y ≫ j = Divisor.points c x →
      y ≫ g = Divisor.points c (σ x)) :
    ∃ f : C ⟶ C, ∀ x, c (.ofAdd x) ≫ f = c (.ofAdd (σ x)) := by
  have iso (x : Points k) : IsIso (shift c x) :=
    ⟨shift c (-x),inverse c x,by simpa only [neg_neg] using inverse c (-x)⟩
  have : ∀ i : Points k, IsOpenImmersion (j ≫ shift c i) := fun _ => by infer_instance
  apply glue c (fun i => j ≫ shift c i) (fun i => g ≫ shift c (σ i)) σ
  · intro x
    refine ⟨x-z,t,?_⟩
    rw [← Category.assoc,e,shifted,show z + (x-z) = x by abel]
  · intro i
    unfold shift
    rw [Category.assoc,Category.assoc,Over.w,Over.w,over]
  · intro i y x hx
    have h : y ≫ j = Divisor.points c (x-i) := by
      rw [sub_eq_add_neg,← shifted,← hx,Category.assoc,Category.assoc,inverse,Category.comp_id]
    rw [← Category.assoc,act y _ h,shifted,map_sub,sub_add_cancel]

end CurveMap
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
