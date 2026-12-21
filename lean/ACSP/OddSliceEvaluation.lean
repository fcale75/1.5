import ACSP.PointImageCommon
import ACSP.OddSlicePull

/-! # Evaluation on the complementary factor with the fiber of the full bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1300000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]


open Scheme.Modules

omit [CharP k 2] [IsCommMonObj X] in
theorem slice_point :
    identityPoint Y ≫ (sliceAt u inc₁ i 0).left = identityPoint X := by
  rw [slice_zero]
  exact congrArg (fun a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X => a.left)
    (one_comp i)

def evaluationMap :
    N ⟶ (pushforward (identityPoint Y)).obj ((pullback (identityPoint X)).obj L) :=
  alongSection (BundleChain.onPoint (slice_point (u := u) (inc₁ := inc₁) (i := i)) (S.iso 0))

omit [CharP k 2] in
theorem evaluation_square (j : OddIndex) :
    alongSection (S.atLevel 0 j) ≫ (pushforward (sliceAt u inc₁ i 0).left).map
      (OddCohomology.atOrigin S.evaluationMap j) =
    OddCohomology.atOrigin (LocalFrameMap.pull (identityPoint X) L) j ≫
      (combineImages _ (slice_point (u := u) (inc₁ := inc₁) (i := i))).inv.app _ := by
  have sq : (sliceAt u inc₁ i 0).left ≫ times X j =
      times Y j ≫ (sliceAt u inc₁ i 0).left :=
    by simpa only [smul_zero] using slice_times u inc₁ i 0 j
  rw [S.atLevel_eq 0 0 j (smul_zero _) sq]
  exact BundleChain.point_map slice_point (S.iso 0) sq (identity_fixed j) (identity_fixed j)

variable [AlgebraicGeometry.IsIntegral Y.left]
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle N j,⊤))

def target : OriginData E N := by
  let T := (pullback (identityPoint X)).obj L
  let triv := (PointImage.trivialization (identity_rat (X := X)) free).trans
    (PointImage.commonFiber identity_rat (identity_rat (X := Y)) T)
  have : Epi S.evaluationMap :=
    PointImage.along_epi identity_rat S.line (BundleChain.onPoint slice_point (S.iso 0))
  refine originTower S.evaluationMap E ey triv zero ?_
  intro j
  have : Epi (OddCohomology.atOrigin S.evaluationMap j) :=
    PointImage.value_epi (IsLocalRing.closedPoint k) S.evaluationMap (identity_fixed j)
  exact PointImage.kernel_acyclic _ triv (free_bundle N S.line j) (S.levels j)

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
