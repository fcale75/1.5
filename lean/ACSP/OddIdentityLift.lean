import ACSP.OddInvariantFactor

/-! # The lift of the identity is the identity on the ideal -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o} (A : OriginData D L) (a : X.left ⟶ X.left)
set_option maxHeartbeats 1200000

open Scheme.Modules

theorem rigid_identity (j : OddIndex) :
    (A.point j).Rigid (A.point j) ((pushforwardId X.left).inv.app (bundle L j)) := by
  refine ⟨(pushforwardId X.left).inv.app (A.fiber j),?_,?_⟩
  · exact ((pushforwardId X.left).inv.naturality (A.value j)).symm
  · rfl

def identityLift : A.FixedLift (𝟙 X.left) where
  over := Category.id_comp _
  times_eq _ := (Category.id_comp _).trans (Category.comp_id _).symm
  iso j := transitionIso L (Category.id_comp (times X j))
  rigid j := by
    change (A.point j).Rigid (A.point j)
      (bundleTransition L (Category.id_comp (times X j)))
    rw [transition_identity]
    exact A.rigid_identity j

variable [CharP k 2] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L) (van : ∀ j, affineAcyclic (bundle L j))

theorem identity_action (z : (A.tower van).Total) :
    A.identityLift.action free van z = z := by
  obtain ⟨j,x,rfl⟩ := Module.DirectLimit.exists_of z
  refine (A.identityLift.action_insert free van j x).trans ?_
  exact congrArg ((A.tower van).insert j) ((A.identityLift.rigid j).pull_identity
    (A.acyclic j) (transition_identity L (times X j)) x)

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
