import StalkInjective
import StalkSurjective
import StalkPullback
import ACSP.LineHomEvaluation

/-! # The two Picard functors are naturally isomorphic on all schemes -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
attribute [local instance] LineClassGroup.group

def equivalence (P : PicardFunctor) (S : Scheme.{0}) : S.Pic ≃+ (P.pic S).A :=
  AddEquiv.ofBijective (toClasses P S) ⟨toClasses_injective P S, toClasses_surjective P S⟩

theorem natural (P : PicardFunctor) {U V : Scheme.{0}} (f : U ⟶ V) (a : V.Pic) :
    equivalence P U (f.picMap a) = P.pull f (equivalence P V a) :=
  toClasses_natural f P a

theorem poincare_of_representation {k : Type} [Field k] [IsAlgClosed k]
    (h : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
      [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom],
      PicardFunctor.representedByLines X) : poincareExistence k :=
  PicardFunctor.poincare_of_lines LineHom.picardGroupFunctor
    (equivalence LineHom.picardGroupFunctor) (natural LineHom.picardGroupFunctor) h

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines

#print axioms ACSP.Inversion.ProjectivePair.Cech.StalkLines.equivalence
#print axioms ACSP.Inversion.ProjectivePair.Cech.StalkLines.natural
#print axioms ACSP.Inversion.ProjectivePair.Cech.StalkLines.poincare_of_representation
