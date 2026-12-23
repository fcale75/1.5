import ACSP.LineHomEvaluation

/-! # The Picard group pullback respects identities and composition -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace PicardFunctor
open Scheme.Modules
attribute [local instance] LineClassGroup.group
variable (P : PicardFunctor) {Y Z : Scheme.{0}}

theorem pull_id (a : (P.pic X).A) : P.pull (𝟙 X) a = a := by
  obtain ⟨L,l,rfl⟩ := (P.pic X).onto a
  rw [← P.pull_cl]
  exact ((P.pic X).iso _ _ _ _).mpr ⟨(pullbackId X).app L⟩

theorem pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (a : (P.pic X).A) :
    P.pull (g ≫ f) a = P.pull g (P.pull f a) := by
  obtain ⟨L,l,rfl⟩ := (P.pic X).onto a
  rw [← P.pull_cl,← P.pull_cl,← P.pull_cl]
  exact ((P.pic Z).iso _ _ _ _).mpr ⟨(pullbackComp g f).symm.app L⟩

theorem tensor_class (l : locallyFreeOne M) (m : locallyFreeOne N)
    (n : locallyFreeOne L) (S : TensorPairing M N L) :
    (P.pic X).cl L n = (P.pic X).cl M l + (P.pic X).cl N m := by
  obtain ⟨B,t,e,⟨R⟩⟩ := (P.pic X).tensor M N l m
  exact (((P.pic X).iso L B n t).mpr (LineAtlas.product_unique l m S R)).trans e

end PicardFunctor
end
end ACSP.Inversion.ProjectivePair.Cech
