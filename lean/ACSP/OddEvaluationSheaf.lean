import ACSP.OddPointImage
import ACSP.PointImageAffine
import ACSP.CechKernelAcyclic

/-! # The evaluation sequence from the line bundle alone

The ideal sheaf at each odd level is the kernel of restriction
to the identity. Affine vanishing for that kernel follows from
affine vanishing for the line bundle.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage


open CategoryTheory.Limits

theorem kernel_acyclic [AlgebraicGeometry.IsIntegral X]
    (b : L ⟶ (pushforward z).obj N) [Epi b]
    (triv : k ≃ₗ[k] Sections p ((pushforward z).obj N) ⊤)
    (free : LocalFrameMap.locallyFreeOne L) (ac : affineAcyclic L) :
    affineAcyclic (kernel b) := by
  have : TopCat.Presheaf.IsFlasque (sequence b).X₃.presheaf := flasque z N
  exact affine_kernel (short b) (fun _ h => affine_surjective b triv free h) ac

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

open Scheme.Modules CategoryTheory.Limits
variable {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {N : (Spec (CommRingCat.of k)).Modules}


theorem identity_rat : identityPoint X ≫ X.hom = 𝟙 _ :=
  Over.w (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

variable [AlgebraicGeometry.IsIntegral X.left]
    (D : Atlas X.left s o) (eq : identityPoint X (IsLocalRing.closedPoint k) = o)
    (free : locallyFreeOne L) (van : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (ac : ∀ j, affineAcyclic (bundle L j))

def evaluationSheaf : OriginData D L := by
  let b := LocalFrameMap.pull (identityPoint X) L
  have : Epi b := PointImage.unit_epi identity_rat free
  let triv := PointImage.trivialization (identity_rat (X := X)) free
  refine originTower b D eq triv van ?_
  intro j
  have : Epi (atOrigin b j) :=
    PointImage.value_epi (IsLocalRing.closedPoint k) b (identity_fixed j)
  exact PointImage.kernel_acyclic (atOrigin b j) triv (free_bundle L free j) (ac j)

variable [CharP k 2]

def evaluationTower : PointedTower D L ac :=
  (evaluationSheaf D eq free van ac).tower ac

omit [CharP k 2] in
theorem evaluation_ideal (j : OddIndex) :
    (evaluationSheaf D eq free van ac).ideal j =
      kernel (atOrigin (LocalFrameMap.pull (identityPoint X) L) j) := rfl
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

