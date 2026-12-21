import ACSP.HamiltonTranslationActions

/-! # From individual theta actions to all pullbacks on the odd tower -/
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



namespace TranslationActions
variable {R} (H : TranslationActions R)

def lifts : Lifts L where
  T := H.T
  K := H.K
  C := H.ext
  S := H.symmetry free
  action := H.act

def geometric : GeometricLifts R (H.lifts free) where
  label := H.label
  inj := H.inj
  killed := H.killed
  onto := H.onto
  translate := H.translate
  symm u a r j g h pair := by
    have := R.minus_iso
    have := LiftSquare.along_isIso (R.minusBundle j)
    have := LiftSquare.along_isIso (R.minusBundle (a*j))
    exact LiftSquare.conjugate_over identity_rat (free_bundle L free (a*j))
      (R.levelIso u a r j) pair (R.minus_commutes u) ((H.act (a*j)).over h)
      (H.symmetry_square free j g) (H.symmetry_square free (a*j) h)

def theta : ThetaCorrespondence R (H.lifts free) :=
  ((H.geometric free).matched free).correspondence free

def functorial : SquareClass.Functorial C
    (q.cechLevels D van et free (H.lifts free) ((H.theta free).transitions free)
      ((H.theta free).torsion free))
    (evaluationTower D eq free zero van).evaluation ev :=
  (H.theta free).functorial q D van et free eq zero

end TranslationActions

end
end ACSP.Arithmetic.HamiltonSplit

