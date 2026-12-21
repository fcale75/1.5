import ACSP.OddFixedClasses
import ACSP.OddAffineInitial
import ACSP.CechThetaPull
import ACSP.RigidBundleScalar

/-! # The action at level one up to a scalar

An automorphism of the evaluation sequence induces the pullback of
any chosen isomorphism of the line bundle, up to a scalar. In particular
one need not reproduce the rigidification to check equivariance. -/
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
    [CharP k 2] (van : ∀ j, affineAcyclic (bundle L j))
    (ρ : Limit D L van →ₗ[k] Limit D L van)
    (compat : ∀ x, ρ ((A.tower van).project x) =
      (A.tower van).project (T.action free van x))


include compat in
theorem on_initial (i : (pullback a).obj L ≅ L) :
    ∃ c : k, ∀ x : firstCohomology X.hom D L,
      ρ (inc D L van 1 (fromBase D L van 1 x)) =
        inc D L van 1 (fromBase D L van 1
          (c • pullFirstOver T.over D D (affine_initial van) (alongSection i) x)) := by
  obtain ⟨j,hj⟩ := initial_bundle (D := D) L (van 1)
  obtain ⟨c,hc⟩ := along_constant (identity_rat (X := X)) free i
    (alongSection (transportIso j (T.iso 1)))
  refine ⟨c,?_⟩
  intro x
  rw [T.on_classes free van ρ compat]
  apply congrArg (inc D L van 1)
  unfold fromBase
  rw [hj,hj,transport_first j (T.iso 1) D T.over (affine_initial van) (van 1),
    hc,pull_post,firstMap_scalar]

end FixedLift
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
