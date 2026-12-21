import ACSP.OddFixedLift
import ACSP.OddRigidComposition

/-! # Rigid pullbacks with the same base map agree on the ideal in the limit -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o} (A : OriginData D L) (a : X.left ⟶ X.left)
set_option maxHeartbeats 1200000


variable {A a} (T : A.FixedLift a) [CharP k 2]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L) (van : ∀ j, affineAcyclic (bundle L j))

theorem FixedLift.compare {j l : OddIndex} (hl : l = j)
    {b : bundle L j ⟶ (Scheme.Modules.pushforward a).obj (bundle L l)}
    (r : (A.point j).Rigid (A.point l) b) (x : A.M j) :
    (A.tower van).insert l (A.pullIdeal T.over r x) =
      T.action free van ((A.tower van).insert j x) := by
  subst l
  have eq := eq_of_heq (A.rigid_equal free r (T.rigid j) ⟨T.iso j,rfl⟩ rfl rfl)
  subst b
  exact (T.action_insert free van j x).symm

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData

