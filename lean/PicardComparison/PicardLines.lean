import PicardPullback
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic

/-! # From the OpenAI representation on line bundles to ACSP
The second hypothesis is the universal property in ModuliSpace.represents.
The first is the remaining comparison of the two Picard groups.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] LineClassGroup.group
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] (P : PicardFunctor)
    (e : ∀ S : Scheme.{0}, S.Pic ≃+ (P.pic S).A)
    (nat : ∀ {U V : Scheme.{0}} (f : U ⟶ V) (a : V.Pic), e U (f.picMap a) = P.pull f (e V a))

def representedByLines (X : Over (Spec (CommRingCat.of k))) : Prop :=
  ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : IsSeparated Z.hom)
    (_ : LocallyOfFiniteType Z.hom) (L : (pullback X.hom Z.hom).Line),
    ∀ (T : Over (Spec (CommRingCat.of k))) (M : (pullback X.hom T.hom).Line),
      ∃! f : T ⟶ Z, ∃ N : T.left.Line,
        M.Isomorphic ((changeParameter X f).lineMap L * (pullback.snd X.hom T.hom).lineMap N)

include nat in
theorem universalAt_of_lines {X Z : Over (Spec (CommRingCat.of k))}
    (L : (pullback X.hom Z.hom).Line)
    (rep : ∀ (T : Over (Spec (CommRingCat.of k))) (M : (pullback X.hom T.hom).Line),
      ∃! f : T ⟶ Z, ∃ N : T.left.Line,
        M.Isomorphic ((changeParameter X f).lineMap L * (pullback.snd X.hom T.hom).lineMap N)) :
    P.universalAt (X := X) (Z := Z)
      (P.fromPullback e X Z ((pullback X.hom Z.hom).pic L)) := by
  apply P.universalAt_of_pullback (B := Scheme.Pic) (fun f => f.picMap) e nat Z
  intro T m
  obtain ⟨M,rfl⟩ := (pullback X.hom T.hom).pic_surjective m
  have eq (f : T ⟶ Z) :
      (∃ N : T.left.Line, M.Isomorphic ((changeParameter X f).lineMap L *
        (pullback.snd X.hom T.hom).lineMap N)) ↔
      ∃ b : T.left.Pic, (pullback X.hom T.hom).pic M =
        (changeParameter X f).picMap ((pullback X.hom Z.hom).pic L) +
        (pullback.snd X.hom T.hom).picMap b := by
    rw [T.left.pic_surjective.exists]
    exact exists_congr fun _ => (pullback X.hom T.hom).pic_eq.symm
  obtain ⟨f,hf,uniq⟩ := rep T M
  exact ⟨f,(eq f).mp hf,fun g hg => uniq g ((eq g).mpr hg)⟩

include nat in
theorem poincare_of_lines [IsAlgClosed k]
    (h : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
      [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom],
      representedByLines X) : poincareExistence k := by
  apply P.poincare_of_smooth_classes
  intro X _ _ _ _ _
  obtain ⟨Z,sep,lft,L,rep⟩ := h X
  exact ⟨Z,sep,lft,_,P.universalAt_of_lines e nat L rep⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
#print axioms ACSP.Inversion.ProjectivePair.Cech.PicardFunctor.poincare_of_lines

