import ACSP.EffectiveCurveOrigin
import ACSP.PicardCurveTests

/-! # A Hamilton generator fixing the origin preserves its class

The pulled back section vanishes at the origin. Division gives an
effective difference. Pulling back once more gives its negative since
the square is inversion. -/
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

attribute [local instance] PicardProducts.c PicardProducts.a
variable (S : PicardProducts C) {a : A}

omit [CharP k 2] in
theorem pointed (b : A) (hb : effective c P b) (hn : effective c P (-b)) : b = 0 := by
  by_contra ne
  obtain ⟨s,x,hx⟩ := hb
  obtain ⟨y,hy⟩ := has_zero c P ne s
  exact negative c P x y hx hy hn

include S in
theorem fixes (H : curveCharts c P.rep a) (u : Shift k) (f : C ⟶ C)
    (act : ∀ x : Points k, c (.ofAdd x) ≫ f = c (.ofAdd (u.endomorphism x))) :
    P.pullClass P f.left a = a := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  let F := P.pullClass P f.left
  have sq (x : Points k) : u.endomorphism (u.endomorphism x) = -x :=
    DFunLike.congr_fun u.square x
  have onto : Function.Surjective u.endomorphism :=
    fun x => ⟨u.endomorphism (-x),by rw [sq,neg_neg]⟩
  have action (x : Points k) : points c x ≫ f.left = points c (u.endomorphism x) :=
    congrArg Over.Hom.left (act x)
  have twice : f ≫ f = (𝟙 C)⁻¹ := by
    apply proper_ext
    intro t
    obtain ⟨x,rfl⟩ := c.surjective t
    change c (.ofAdd x.toAdd) ≫ _ = _
    rw [← Category.assoc,act,act,sq,GrpObj.comp_inv,Category.comp_id,← map_inv]
    rfl
  have fix : F (F a) = a := by
    unfold F
    rw [← P.pull_comp P P,← Over.comp_left,twice]
    have reps := P.representatives S.double S.triple (S.universal.faces P S.double S.triple) c
    exact curve_symmetric c P.rep a reps H
  have diff : effective c P (F a - a) := by
    let D := frames c P a
    obtain ⟨s,hs⟩ := H.exists_section D
    have zero := H.zero_locus D hs
    obtain ⟨t,ht⟩ := pull_values c P f.left u.endomorphism action a s
    have van : valAt c P (F a) 0 t = 0 := by
      by_contra bad
      exact (ht 0).mp bad (by rw [map_zero]; exact zero.1)
    obtain ⟨x,hx⟩ := onto (.some 0 0 (finite_zero k))
    have nz := (ht x).mpr (zero.2 _ (by rw [hx]; simp))
    have T := P.product (F a - a) a
    rw [sub_add_cancel] at T
    obtain ⟨w,hw⟩ := (PointFrames.divide_global (frames c P (F a - a)) D
      (frames c P (F a)) T s zero (H.simple_zero D hs) t).mp van
    refine ⟨w,x,((product_ne c P T w s x).mp ?_).1⟩
    rw [hw]
    exact nz
  apply sub_eq_zero.mp
  refine pointed c P (F a - a) diff ?_
  have eq : F (F a-a) = -(F a-a) := by rw [map_sub,fix,neg_sub]
  rw [← eq]
  obtain ⟨s,x,hx⟩ := diff
  obtain ⟨t,ht⟩ := pull_values c P f.left u.endomorphism action (F a-a) s
  obtain ⟨y,rfl⟩ := onto x
  exact ⟨t,y,(ht y).mpr hx⟩

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
