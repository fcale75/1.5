import ACSP.HamiltonTranslationPullback
import ACSP.OddTorsionMotions

/-! # The actions at all odd levels from invariance of the individual bundles -/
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



namespace PullbackClasses

def invariantLevels : Prop :=
  ∀ j, (motions R.points j).preserves (OddCohomology.bundle L j)

def translations (h : R.invariantLevels) : TranslationActions R where
  T j := (motions R.points j).Pair (OddCohomology.bundle L j)
  K j := PointGroup X₀ j
  ext j := (motions R.points j).extension identity_rat (free_bundle L free j)
  surj j := (motions R.points j).surjective identity_rat (free_bundle L free j) (h j)
  act j := (motions R.points j).action identity_rat (free_bundle L free j)
  label j := torsionLabel j
  inj j := torsionInj j
  killed _ x := x.toMul.toAdd.property
  onto j := torsionOnto j
  translate j := motion_point R.points j

end PullbackClasses

end
end ACSP.Arithmetic.HamiltonSplit

