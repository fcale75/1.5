import DualClosed
import ClassCoordinates
import UniversalFibre

/-! # The class of the fibre is independent of the chosen Picard scheme -/
namespace ACSP.PicardDual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
noncomputable section
set_option maxHeartbeats 1600000
variable {k : Type} [Field k] {X : SchFT k} {D : AGp (Sp k)}
    {x : OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.star k ⟶ X}
    {p : Lines X (over D.alg)} (S : ModuliSpace X)
open ACSP.Inversion.ProjectivePair.Cech LocalFrameMap
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] LineClassGroup.group
local notation "C" => LineHom.picardGroupFunctor
local notation "pt" => Over.mk (𝟙 (Sp k))
local notation "inc" y => Limits.prod.lift (𝟙 (over X)) (toBase (over X) ≫ y)

theorem classify_at (p : Lines X (over D.alg)) (y : pt ⟶ over D.alg) :
    (atPt X (y ≫ classify S p)).picMap ((Moduli.prod X S.P).pic S.universal) =
      (atPt X y).picMap p := by
  let v := (Moduli.prod X S.P).pic S.universal
  have eq : specializeLine X (y ≫ classify S p) v = specializeLine X y p := by
    have : Unique (pt).left := inferInstanceAs (Unique (Sp k))
    apply toFam_injective_of_unique
    rw [toFam_specialize,show toFam X v = Fam.ofLine S.universal from toFam_pic _]
    exact classify_pull S y
  have e := congrArg (atPt X (𝟙 pt)).picMap eq
  change (atPt X (𝟙 pt)).picMap ((Moduli.act X _).picMap v) =
    (atPt X (𝟙 pt)).picMap ((Moduli.act X y).picMap p) at e
  rw [Scheme.Hom.picMap_picMap,Scheme.Hom.picMap_picMap,← atPt_comp,← atPt_comp] at e
  erw [Category.id_comp,Category.id_comp] at e
  exact e

theorem compare_slice {Y : Over (Sp k)} (y : pt ⟶ Y) :
    (inc y).left ≫ (Over.prodLeftIsoPullback (over X) Y).hom = atPt X y := by
  apply pullback.hom_ext
  · rw [Category.assoc,Over.prodLeftIsoPullback_hom_fst,← Over.comp_left,Limits.prod.lift_fst]
    exact (atPt_fst (X := X) y).symm
  · rw [Category.assoc,Over.prodLeftIsoPullback_hom_snd,← Over.comp_left,Limits.prod.lift_snd]
    exact (atPt_snd (X := X) y).symm

theorem compare_class {Y : Over (Sp k)} (y : pt ⟶ Y) (v : Lines X Y) :
    (C).pull (inc y).left ((C).fromPullback (StalkLines.equivalence (C)) (over X) Y v) =
      StalkLines.equivalence (C) X.X ((atPt X y).picMap v) := by
  rw [StalkLines.natural]
  change (C).pull _ ((C).pull (Over.prodLeftIsoPullback (over X) Y).hom
    (StalkLines.equivalence (C) _ v)) = _
  rw [← (C).pull_comp,compare_slice]
  rfl

include S in
theorem in_universal [IsProper D.alg.π] (r : RepresentsZero X x D p)
    (H : PicardSystem.Poincare (over X)) {A : Type} [AddCommGroup A] (P : PicardSystem X.X A) :
    ∃ j : over D.alg ⟶ H.parameter, IsClosedImmersion j.left ∧
      ∀ y : pt ⟶ over D.alg,
        Nonempty ((Scheme.Modules.pullback (inc (y ≫ j)).left).obj H.bundle ≅
          P.rep (P.readPic ((atPt X y).picMap p))) := by
  let a := (Moduli.prod X S.P).pic S.universal
  have h : (C).universalAt (X := over X) (Z := S.P)
      ((C).fromPullback (StalkLines.equivalence (C)) (over X) S.P a) :=
    (C).universalAt_of_lines (X := over X) (Z := S.P)
      (StalkLines.equivalence (C)) (StalkLines.natural (C)) S.universal
      (fun T M => S.represents (T := T) M)
  obtain ⟨i,hi⟩ := h.identify H
  have := classify_closed S r
  refine ⟨classify S p ≫ i.hom,?_,?_⟩
  · rw [Over.comp_left]
    have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
    infer_instance
  intro y
  rw [← Category.assoc]
  apply (((C).pic X.X).iso _ _ (pullback_line_class _ H.line) (P.line _)).mp
  rw [(C).pull_cl]
  have e := hi (y ≫ classify S p)
  rw [compare_class] at e
  unfold a at e
  rw [classify_at] at e
  exact e.symm.trans ((P.readPic_eq _ _).mp rfl)

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.in_universal
