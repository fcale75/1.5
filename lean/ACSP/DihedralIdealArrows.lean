import ACSP.DihedralNormalizedArrows

/-! # The normalized maps restrict to the sheaves of sections vanishing at the point -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1500000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _)
    {a b c : C} {f g h : X ⟶ X}
open BundleChain CategoryTheory.Limits

abbrev vanishing (a : C) := kernel (Q.evaluate rat a)
abbrev includeVanishing (a : C) := kernel.ι (Q.evaluate rat a)

def sequenceMap (u : z ≫ f = z) (r : Q.pullClass Q f a = b) :
    PointImage.sequence (Q.evaluate rat a) ⟶
      (PointImage.sequence (Q.evaluate rat b)).map (pushforward f) := by
  let T := PointImage.sequence (Q.evaluate rat b)
  have : Mono (T.map (pushforward f)).f := (pushforward f).map_mono T.f
  have ex := (PointImage.short (Q.evaluate rat b)).exact.map_of_mono_of_preservesKernel
    (pushforward f) inferInstance inferInstance
  have hz : (Q.includeVanishing rat a ≫ Q.arrow rat u r) ≫ (pushforward f).map (Q.evaluate rat b) =
      0 := by
    rw [Category.assoc,show _ = _ from Q.arrow_normal rat u r,← Category.assoc,
      includeVanishing,kernel.condition,zero_comp]
  exact ⟨ex.lift _ hz,Q.arrow rat u r,PointImage.act u _,ex.lift_f _ hz,Q.arrow_normal rat u r⟩

def idealArrow (u : z ≫ f = z) (r : Q.pullClass Q f a = b) :
    Q.vanishing rat a ⟶ (pushforward f).obj (Q.vanishing rat b) :=
  (Q.sequenceMap rat u r).τ₁

theorem ideal_square (u : z ≫ f = z) (r : Q.pullClass Q f a = b) :
    Q.idealArrow rat u r ≫ (pushforward f).map (Q.includeVanishing rat b) =
      Q.includeVanishing rat a ≫ Q.arrow rat u r :=
  (Q.sequenceMap rat u r).comm₁₂

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

theorem ideal_one (a : C) :
    Q.idealArrow rat (Category.comp_id z) (Q.pull_id a) =
      (pushforwardId X).inv.app (Q.vanishing rat a) := by
  apply (cancel_mono ((pushforward (𝟙 X)).map (Q.includeVanishing rat a))).mp
  rw [Q.ideal_square,Q.arrow_one]
  exact (pushforwardId X).inv.naturality _

theorem ideal_comp (e : g ≫ f = h) (hh : h ≫ p = p)
    (u : z ≫ f = z) (v : z ≫ g = z) (w : z ≫ h = z)
    (r : Q.pullClass Q f a = b) (s : Q.pullClass Q g b = c) (t : Q.pullClass Q h a = c) :
    chain e (Q.idealArrow rat u r) (Q.idealArrow rat v s) = Q.idealArrow rat w t := by
  apply (cancel_mono ((pushforward h).map (Q.includeVanishing rat c))).mp
  rw [← post_chain,Q.ideal_square,Q.ideal_square,← mid_chain,Q.ideal_square,
    pre_chain,Q.arrow_comp rat e hh u v w r s t]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
