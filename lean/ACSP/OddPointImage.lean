import ACSP.PointImageSequence
import ACSP.OddOriginData

/-! # Construction of the tower from one evaluation at the identity -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 1600000

namespace OddCohomology
open scoped Classical

open Scheme.Modules CategoryTheory.Limits
variable {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {N : (Spec (CommRingCat.of k)).Modules}

abbrev identityPoint (X : Over (Spec (CommRingCat.of k))) [GrpObj X] :
    Spec (CommRingCat.of k) ⟶ X.left :=
  (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X).left

theorem identity_fixed (j : OddIndex) : identityPoint X ≫ times X j = identityPoint X := by
  let z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X := 1
  change (z ≫ (𝟙 X)^j.n).left = z.left
  rw [comp_pow,Category.comp_id]
  change ((1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)^j.n).left = _
  rw [one_pow]

variable (b : L ⟶ (pushforward (identityPoint X)).obj N)

abbrev atOrigin (j : OddIndex) :=
  PointImage.value b (identity_fixed j)

def originTower [Epi b] (D : Atlas X.left s o)
    (eq : identityPoint X (IsLocalRing.closedPoint k) = o)
    (triv : k ≃ₗ[k] Sections X.hom ((pushforward (identityPoint X)).obj N) ⊤)
    (van : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (ac : ∀ j, affineAcyclic (kernel (atOrigin b j))) : OriginData D L := by
  have epi (j : OddIndex) : Epi (atOrigin b j) :=
    PointImage.value_epi (IsLocalRing.closedPoint k) b (identity_fixed j)
  refine {
    ideal := fun j => kernel (atOrigin b j)
    fiber := fun _ => (pushforward (identityPoint X)).obj N
    sub := fun j => kernel.ι (atOrigin b j)
    value := atOrigin b
    zero := fun j => kernel.condition (atOrigin b j)
    point := fun j => PointImage.point _ eq D (atOrigin b j) triv (van j) (ac j)
    acyclic := ac
    rigid := ?_ }
  intro i j h
  exact ⟨PointImage.act (identity_fixed (ratio h)) N,
    PointImage.transition b (step_eq h) (identity_fixed _) (identity_fixed i) (identity_fixed j),
    PointImage.act_global (identity_fixed (ratio h)) (N := N) (triv 1)⟩
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

