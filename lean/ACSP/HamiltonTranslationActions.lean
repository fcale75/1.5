import ACSP.HamiltonInversionBundle
import ACSP.ThetaInversionSymmetry
import ACSP.HamiltonGeometricLifts

/-! # Inversion on the theta extensions is determined by the line bundle -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical


variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {L : X.left.Modules} (van : ∀ j : OddIndex, affineAcyclic (OddCohomology.bundle L j))
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    (et : LocalFrameMap.oddEtale X) (free : LocalFrameMap.locallyFreeOne L)
    (B : Lifts L) (P : B.Graphs)

set_option maxHeartbeats 1000000

variable (labels : ThetaLabels B P X₀)

variable (eq : identityPoint X (IsLocalRing.closedPoint k) = o)
    (zero : ∀ j, Subsingleton Γ(OddCohomology.bundle L j,⊤))

variable {B P labels}
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀} (R : PullbackClasses C ev L)



structure TranslationActions where
  T : OddIndex → Type
  K : OddIndex → Type
  [groupT : ∀ j, Group (T j)]
  [groupK : ∀ j, Group (K j)]
  ext : ∀ j, ThetaExtension k (T j) (K j)
  surj : ∀ j, Function.Surjective (ext j).q
  act : ∀ j, ThetaLinearization X.hom (OddCohomology.bundle L j) (ext j)
  label : ∀ j, Additive (K j) →+ X₀
  inj : ∀ j, Function.Injective (label j)
  killed : ∀ j x, j.n^2 • label j x = 0
  onto : ∀ (j : OddIndex) x, j.n^2 • x = 0 → ∃ y, label j y = x
  translate : ∀ j (g : T j) (x : X₀),
    R.points (.ofAdd x) ≫ Over.homMk ((act j).translate g) ((act j).over g) =
      R.points (.ofAdd (x + label j (Additive.ofMul ((ext j).q g))))

attribute [instance] TranslationActions.groupT TranslationActions.groupK

namespace TranslationActions
variable {R} (H : TranslationActions R)

omit [CharP k 2] [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsAlgClosed k] in
theorem commutes (j : OddIndex) (x y : H.K j) : x*y = y*x := by
  apply Additive.ofMul.injective
  apply H.inj j
  rw [ofMul_mul,ofMul_mul,map_add,map_add,add_comm]

omit [CharP k 2] [IsCommMonObj X] in
theorem inverse_translation (j : OddIndex) (g : H.T j) :
    (H.act j).translate g⁻¹ ≫ (R.f (-1)).left =
      (R.f (-1)).left ≫ (H.act j).translate g := by
  let t (v : H.T j) : X ⟶ X :=
    Over.homMk ((H.act j).translate v) ((H.act j).over v)
  apply OddCohomology.detect R.points (t g⁻¹ ≫ R.f (-1)) (R.f (-1) ≫ t g)
  intro x
  unfold t
  rw [← Category.assoc,H.translate,R.realizes,← Category.assoc,R.realizes,H.translate,
    map_neg,map_one,map_inv,ofMul_inv,map_neg]
  change R.points (.ofAdd (-(x + -_))) = R.points (.ofAdd (-x + _))
  rw [neg_add,neg_neg]

def symmetry (j : OddIndex) : (H.ext j).Symmetry :=
  Classical.choose ((H.act j).symmetry_exists identity_rat (free_bundle L free j)
    (R.minusBundle j) (Over.w _) (H.surj j) (H.commutes j) (H.inverse_translation j))

omit [CharP k 2] [IsCommMonObj X] in
theorem symmetry_square (j : OddIndex) (g : H.T j) :
    LiftSquare (R.f (-1)).left (alongSection (R.minusBundle j))
      ((H.act j).lift g) ((H.act j).lift ((H.symmetry free j).s g)) :=
  Classical.choose_spec ((H.act j).symmetry_exists identity_rat (free_bundle L free j)
    (R.minusBundle j) (Over.w _) (H.surj j) (H.commutes j) (H.inverse_translation j)) g

end TranslationActions

end
end ACSP.Arithmetic.HamiltonSplit

