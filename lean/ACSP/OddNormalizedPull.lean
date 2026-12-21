import ACSP.PointImageNormalize
import ACSP.OddEvaluationSheaf
import ACSP.OddPointDetection

/-! # The canonical evaluation tower admits rigidified pullbacks -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

open Scheme.Modules
variable {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {N : (Spec (CommRingCat.of k)).Modules}


variable [AlgebraicGeometry.IsIntegral X.left]
    (D : Atlas X.left s o) (eq : identityPoint X (IsLocalRing.closedPoint k) = o)
    (free : locallyFreeOne L) (van : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (ac : ∀ j, affineAcyclic (bundle L j))

omit [AlgebraicGeometry.IsIntegral X.left] in
include free in
theorem free_point : locallyFreeOne ((pullback (identityPoint X)).obj L) := by
  intro x
  obtain ⟨U,h,e,t⟩ := free (identityPoint X x)
  exact ⟨identityPoint X ⁻¹ᵁ U,h,_,inverseImage_frame (identityPoint X) t⟩

theorem normalized {f : X.left ⟶ X.left} (fixed : identityPoint X ≫ f = identityPoint X)
    {i j : OddIndex} (b : (pullback f).obj (bundle L i) ≅ bundle L j) :
    ∃ c : kˣ, ((evaluationSheaf D eq free van ac).point i).Rigid
      ((evaluationSheaf D eq free van ac).point j) (alongSection (PointImage.rescale X.hom b c)) := by
  let z := identityPoint X
  let T := (pullback z).obj L
  let triv := PointImage.trivialization (identity_rat (X := X)) free
  obtain ⟨c,hc⟩ := PointImage.normalize identity_rat (free_point free) triv fixed b
    (PointImage.fiberIso L (identity_fixed i)) (PointImage.fiberIso L (identity_fixed j))
  refine ⟨c,PointImage.act fixed T,?_,PointImage.act_global fixed (N := T) (triv 1)⟩
  change alongSection (PointImage.rescale X.hom b c) ≫ (pushforward f).map
    (PointImage.value (LocalFrameMap.pull z L) (identity_fixed j)) =
      PointImage.value (LocalFrameMap.pull z L) (identity_fixed i) ≫ PointImage.act fixed T
  rw [PointImage.value_restriction,PointImage.value_restriction]
  exact hc

omit [AlgebraicGeometry.IsIntegral X.left] in
theorem realizes_fixed {O G : Type} [Semiring O] [AddCommGroup G]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {ev : O →+* AddMonoid.End G} {v : O} {f : X ⟶ X} (r : realizes u ev v f) :
    identityPoint X ≫ f.left = identityPoint X := by
  have h := r 0
  rw [map_zero (ev v),ofAdd_zero,map_one] at h
  exact congrArg (fun m : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X => m.left) h
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

