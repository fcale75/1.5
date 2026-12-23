import DualClosed
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj

/-! # Addition on the parameter scheme agrees with tensor product of fibres -/
namespace ACSP.PicardDual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
noncomputable section
set_option maxHeartbeats 420000
variable {k : Type} [Field k] {X : SchFT k} {D : AGp (Sp k)}
    {x : OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.star k ⟶ X}
    {p : Lines X (over D.alg)} (S : ModuliSpace X)
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local implicit_reducible] AGp.over
local notation "pt" => Over.mk (𝟙 (Sp k))

theorem eval_comp {Y T : Over (Sp k)} (f : Y ⟶ T) (q : Lines X T) (y : pt ⟶ Y) :
    (atPt X y).picMap (specializeLine X f q) = (atPt X (y ≫ f)).picMap q := by
  change (atPt X y).picMap ((act X f).picMap q) = _
  rw [Scheme.Hom.picMap_picMap,atPt_comp]

theorem eval_mul (r : RepresentsZero X x D p) (y z : pt ⟶ D.over) :
    (atPt X (y*z)).picMap p = (atPt X y).picMap p + (atPt X z).picMap p := by
  let t := CartesianMonoidalCategory.lift y z
  have h := congrArg (atPt X t).picMap r.add
  change (atPt X t).picMap (specializeLine X D.mulOver p) =
    (atPt X t).picMap (specializeLine X (CartesianMonoidalCategory.fst D.over D.over) p +
      specializeLine X (CartesianMonoidalCategory.snd D.over D.over) p) at h
  erw [map_add,eval_comp,eval_comp,eval_comp] at h
  unfold t at h
  rw [lift_fst,lift_snd] at h
  exact h

def fibreHom (r : RepresentsZero X x D p) : Additive (pt ⟶ D.over) →+ X.X.Pic :=
  AddMonoidHom.mk' (fun y => (atPt X y.toMul).picMap p)
    (fun y z => eval_mul r y.toMul z.toMul)

theorem eval_injective (r : RepresentsZero X x D p) :
    Function.Injective (fibreHom r) := by
  intro y z h
  have u : specializeLine X y.toMul p = specializeLine X z.toMul p := by
    let g := OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.fst X (OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.star k)
    let e := atPt X (𝟙 pt)
    have inv : g ≫ e = 𝟙 _ := by
      rw [← cancel_mono g,Category.assoc,Category.id_comp]
      unfold e g
      erw [atPt_fst,Category.comp_id]
    have eq : e.picMap (specializeLine X y.toMul p) = e.picMap (specializeLine X z.toMul p) := by
      unfold e
      erw [eval_comp,eval_comp,Category.id_comp,Category.id_comp]
      exact h
    have t := congrArg g.picMap eq
    rw [Scheme.Hom.picMap_picMap,Scheme.Hom.picMap_picMap,inv,Scheme.Hom.id_picMap] at t
    exact t
  have n : Neutral X (specializeLine X z.toMul p) := by
    intro K _ _ i t
    rw [specializeLine_specializeLine]
    exact r.neutral i _
  exact congrArg Additive.ofMul ((r.universal _ n (r.based.specialize z.toMul)).unique u rfl)

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.eval_injective
