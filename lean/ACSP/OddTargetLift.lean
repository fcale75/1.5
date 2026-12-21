import ACSP.OddFixedLift
import ACSP.OddSliceRigid
import ACSP.OddNormalizedPull

/-! # Lifting an origin-preserving endomorphism on the complementary factor -/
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

variable [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zeroX : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (zeroY : ∀ j, Subsingleton Γ(bundle N j,⊤))

variable {b : Y.left ⟶ Y.left} (fixed : identityPoint Y ≫ b = identityPoint Y)

omit [CharP k 2] [IsCommMonObj X] [AlgebraicGeometry.IsIntegral X.left] in
include fixed in
theorem target_normalize (j : OddIndex)
    (i₀ : (pullback b).obj (bundle N j) ≅ bundle N j) :
    ∃ β : (pullback b).obj (bundle N j) ≅ bundle N j,
      ((S.target E ey free zeroY).point j).Rigid ((S.target E ey free zeroY).point j)
        (alongSection β) := by
  let T := (pullback (identityPoint X)).obj L
  let triv := (PointImage.trivialization (identity_rat (X := X)) free).trans
    (PointImage.commonFiber identity_rat (identity_rat (X := Y)) T)
  let e := slice_point (u := u) (inc₁ := inc₁) (i := i)
  let t := BundleChain.onPoint e (S.iso 0)
  let c := PointImage.fiberIso N (identity_fixed j) ≪≫ t
  obtain ⟨a,ha⟩ := PointImage.normalize identity_rat (free_point free) triv fixed i₀ c c
  refine ⟨PointImage.rescale Y.hom i₀ a,PointImage.act fixed T,?_,
    PointImage.act_global fixed (N := T) (triv 1)⟩
  change alongSection (PointImage.rescale Y.hom i₀ a) ≫ (pushforward b).map
    (PointImage.value (alongSection t) (identity_fixed j)) =
      PointImage.value (alongSection t) (identity_fixed j) ≫ PointImage.act fixed T
  rw [PointImage.value_along]
  exact ha

def targetLift (over : b ≫ Y.hom = Y.hom)
    (comm : ∀ j, b ≫ times Y j = times Y j ≫ b)
    (β : ∀ j, (pullback b).obj (bundle N j) ≅ bundle N j) :
    (S.target E ey free zeroY).FixedLift b where
  over := over
  times_eq := comm
  iso j := (S.target_normalize E ey free zeroY fixed j (β j)).choose
  rigid j := (S.target_normalize E ey free zeroY fixed j (β j)).choose_spec

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
