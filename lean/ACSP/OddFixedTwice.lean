import ACSP.GroupSchemeOrigin
import ACSP.CechChainScalars
import ACSP.PointImageComposite

/-! # An involution rigidified at the origin squares to the identity on each bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o} (A : OriginData D L) (a : X.left ⟶ X.left)
set_option maxHeartbeats 1200000


open Scheme.Modules BundleChain
namespace FixedLift
variable {A a} (T : A.FixedLift a)
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L)

include free in
theorem twice (ha : a ≫ a = 𝟙 X.left) (j : OddIndex) :
    chain ha (alongSection (T.iso j)) (alongSection (T.iso j)) =
      (pushforwardId X.left).inv.app (bundle L j) := by
  apply PointSequence.Rigid.equal (identityPoint_over X) (free_bundle L free j)
    (A.rigid_identity j) ((T.rigid j).chain_rigid (T.rigid j) ha)
  exact ⟨transitionIso L (Category.id_comp (times X j)),(transition_identity L _).symm⟩

end FixedLift
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
