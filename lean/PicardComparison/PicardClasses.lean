import ACSP.PicardPullbackLaws
import SmoothGroup

/-! # The Picard scheme hypothesis in terms of classes

A representation of the functor of line classes modulo classes from the
base suffices. The group of line classes can be supplied in any concrete
model equipped with the comparison to invertible sheaves. The base ranges
over arbitrary schemes. Smoothness of the group is automatic here.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LocalFrameMap PicardSystem
noncomputable section
attribute [local instance] LineClassGroup.group
set_option maxHeartbeats 2000000

variable {k : Type} [Field k] (P : PicardFunctor)
    {X Y Z : Over (Spec (CommRingCat.of k))}

def representsAt (a : (P.pic (X ⨯ Z).left).A) (m : (P.pic (X ⨯ Y).left).A)
    (f : Y ⟶ Z) : Prop :=
  ∃ b : (P.pic Y.left).A, m = P.pull (prod.map (𝟙 X) f).left a +
    P.pull (prod.snd : X ⨯ Y ⟶ Y).left b

theorem representsAt_iff {L : (X ⨯ Z).left.Modules} {M : (X ⨯ Y).left.Modules}
    (l : locallyFreeOne L) (m : locallyFreeOne M) (f : Y ⟶ Z) :
    P.representsAt (X := X) ((P.pic _).cl L l) ((P.pic _).cl M m) f ↔ FamilyTwist L M f := by
  let j := (prod.map (𝟙 X) f).left
  let p := (prod.snd : X ⨯ Y ⟶ Y).left
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨N,n,rfl⟩ := (P.pic _).onto b
    obtain ⟨B,t,eq,⟨T⟩⟩ := (P.pic _).tensor _ _ (pullback_line_class j l)
      (pullback_line_class p n)
    rw [P.pull_cl j L l, P.pull_cl p N n] at eq
    obtain ⟨e⟩ := ((P.pic _).iso B M t m).mp (eq.trans h.symm)
    exact ⟨N,n,⟨T.transport (Iso.refl _) (Iso.refl _) e⟩⟩
  · rintro ⟨N,n,⟨T⟩⟩
    refine ⟨(P.pic _).cl N n, ?_⟩
    rw [← P.pull_cl, ← P.pull_cl]
    exact P.tensor_class _ _ m T

/-- The precise class-level statement needed from representability. -/
def representsClasses (X : Over (Spec (CommRingCat.of k))) : Prop :=
  ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : IsSeparated Z.hom)
    (_ : LocallyOfFiniteType Z.hom) (a : (P.pic (X ⨯ Z).left).A),
      ∀ (Y : Over (Spec (CommRingCat.of k))) (m : (P.pic (X ⨯ Y).left).A),
        ∃! f : Y ⟶ Z, P.representsAt (X := X) a m f

theorem poincare_of_smooth_classes [IsAlgClosed k]
    (h : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
      [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom],
      P.representsClasses X) : poincareExistence k := by
  intro X _ _ _ _ _
  have : Smooth X.hom := ACSP.smooth_group X
  obtain ⟨Z,sep,lft,a,univ⟩ := h X
  obtain ⟨L,l,rfl⟩ := (P.pic _).onto a
  refine ⟨Z,sep,lft,L,l,?_⟩
  intro Y M m
  obtain ⟨f,hf,uniq⟩ := univ Y ((P.pic _).cl M m)
  exact ⟨f,(P.representsAt_iff l m f).mp hf,
    fun g hg => uniq g ((P.representsAt_iff l m g).mpr hg)⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardFunctor

#print axioms ACSP.Inversion.ProjectivePair.Cech.PicardFunctor.poincare_of_smooth_classes
