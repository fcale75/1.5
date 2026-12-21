import ACSP.OddInitialPullback

/-! # Transport from the original bundle to the initial subspace -/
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


variable [IsCommMonObj X] [IsAlgClosed k] (et : oddEtale X)
include compat in
theorem on_space (i : (pullback a).obj L ≅ L) :
    ∃ c : k, ∀ z : space D L van 1, ρ z.val =
      (initial D L van et free (c • pullFirstOver T.over D D (affine_initial van)
        (alongSection i) ((initial D L van et free).symm z))).val := by
  obtain ⟨c,hc⟩ := T.on_initial free van ρ compat i
  refine ⟨c,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := (initial D L van et free).surjective z
  rw [LinearEquiv.symm_apply_apply]
  exact hc x

end FixedLift
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
