import UniversalComparison

/-! # Comparison with the pullback presentation of the Picard scheme

OpenAI's ModuliSpace uses the scheme pullback of X and Y over the field.
ACSP uses the categorical product in Over. This file handles that difference
and the passage between any two naturally isomorphic Picard groups.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] LineClassGroup.group
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] (P : PicardFunctor) {X Y Z : Over (Spec (CommRingCat.of k))}

def changeParameter (X : Over (Spec (CommRingCat.of k))) (f : Y ⟶ Z) :
    pullback X.hom Y.hom ⟶ pullback X.hom Z.hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

theorem changeParameter_natural (f : Y ⟶ Z) :
    (Over.prodLeftIsoPullback X Y).hom ≫ changeParameter X f =
      (prod.map (𝟙 X) f).left ≫ (Over.prodLeftIsoPullback X Z).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,changeParameter,pullback.lift_fst,Over.prodLeftIsoPullback_hom_fst,
      Category.assoc,Over.prodLeftIsoPullback_hom_fst,← Over.comp_left,prod.map_fst,Category.comp_id]
  · rw [Category.assoc,changeParameter,pullback.lift_snd,← Category.assoc,
      Over.prodLeftIsoPullback_hom_snd,Category.assoc,Over.prodLeftIsoPullback_hom_snd]
    symm
    rw [← Over.comp_left,prod.map_snd,Over.comp_left]

variable {B : Scheme.{0} → Type} [∀ S, AddCommGroup (B S)]
    (read : ∀ {U V : Scheme.{0}}, (U ⟶ V) → B V →+ B U)
    (e : ∀ S, B S ≃+ (P.pic S).A)
    (nat : ∀ {U V : Scheme.{0}} (f : U ⟶ V) (a : B V), e U (read f a) = P.pull f (e V a))

def fromPullback (X Y : Over (Spec (CommRingCat.of k))) :
    B (pullback X.hom Y.hom) ≃+ (P.pic (X ⨯ Y).left).A where
  toFun a := P.pull (Over.prodLeftIsoPullback X Y).hom (e _ a)
  invFun m := (e _).symm (P.pull (Over.prodLeftIsoPullback X Y).inv m)
  left_inv a := by dsimp only; rw [← P.pull_comp, Iso.inv_hom_id,P.pull_id,AddEquiv.symm_apply_apply]
  right_inv m := by dsimp only; rw [AddEquiv.apply_symm_apply,← P.pull_comp,Iso.hom_inv_id,P.pull_id]
  map_add' a b := by rw [map_add, map_add]

include nat in
theorem universalAt_of_pullback (Z : Over (Spec (CommRingCat.of k)))
    (a : B (pullback X.hom Z.hom))
    (u : ∀ (T : Over (Spec (CommRingCat.of k))) (m : B (pullback X.hom T.hom)),
      ∃! f : T ⟶ Z, ∃ b : B T.left,
        m = read (changeParameter X f) a + read (pullback.snd X.hom T.hom) b) :
    P.universalAt (X := X) (Z := Z) (P.fromPullback e X Z a) := by
  intro T m
  obtain ⟨v,rfl⟩ := (P.fromPullback e X T).surjective m
  have eq (f : T ⟶ Z) : (∃ b : B T.left,
      v = read (changeParameter X f) a + read (pullback.snd X.hom T.hom) b) ↔
      P.representsAt (X := X) (P.fromPullback e X Z a) (P.fromPullback e X T v) f := by
    unfold representsAt
    rw [(e T.left).surjective.exists]
    apply exists_congr
    intro b
    rw [← (P.fromPullback e X T).injective.eq_iff]
    change (P.pull (Over.prodLeftIsoPullback X T).hom (e _ v) =
      P.pull (Over.prodLeftIsoPullback X T).hom (e _ (_ + _))) ↔
      _ = P.pull _ (P.pull (Over.prodLeftIsoPullback X Z).hom (e _ a)) + _
    rw [map_add,map_add,nat,nat,← P.pull_comp,← P.pull_comp,← P.pull_comp,
      changeParameter_natural,Over.prodLeftIsoPullback_hom_snd]
    rfl
  obtain ⟨f,hf,uniq⟩ := u T v
  exact ⟨f,(eq f).mp hf,fun g hg => uniq g ((eq g).mpr hg)⟩

include nat in
theorem representsClasses_of_pullback (Z : Over (Spec (CommRingCat.of k)))
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] (a : B (pullback X.hom Z.hom))
    (u : ∀ (T : Over (Spec (CommRingCat.of k))) (m : B (pullback X.hom T.hom)),
      ∃! f : T ⟶ Z, ∃ b : B T.left,
        m = read (changeParameter X f) a + read (pullback.snd X.hom T.hom) b) :
    P.representsClasses X := by
  refine ⟨Z,inferInstance,inferInstance,P.fromPullback e X Z a,?_⟩
  exact P.universalAt_of_pullback read e nat Z a u

end
end ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
#print axioms ACSP.Inversion.ProjectivePair.Cech.PicardFunctor.representsClasses_of_pullback

