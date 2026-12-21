import ACSP.HamiltonPullbackClasses
import ACSP.ThetaSquareIndependent

/-! # One family of theta correspondences for all integral similitudes

The correspondence at scalar matrices supplies the transitions
of the odd tower, even if the bundle isomorphism chosen using
Picard classes differs from the canonical one.
-/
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



structure ThetaCorrespondence (B : Lifts L) where
  label : ∀ j, Additive (B.K j) →+ X₀
  inj : ∀ j, Function.Injective (label j)
  killed : ∀ j x, j.n^2 • label j x = 0
  onto : ∀ (j : OddIndex) x, j.n^2 • x = 0 → ∃ y, label j y = x
  graph : ∀ (u : O) (a : OddIndex), C.scales u a → ∀ j,
    ThetaExtension.Symmetry.Pullback (B.S j) (B.S (a*j))
  lifts : ∀ u a r j x y, ev u (label (a*j) y) = label j x →
    (graph u a r j).Over x.toMul y.toMul
  square : ∀ u a r j g h, (g,h) ∈ (graph u a r j).graph →
    LiftSquare (R.f u).left (alongSection (R.levelIso u a r j))
      ((B.action j).lift g) ((B.action (a*j)).lift h)

namespace ThetaCorrespondence
variable {R} (H : ThetaCorrespondence R B)

def transitions : B.Graphs where
  graph a j := H.graph _ a (C.scalar a) j
  lifts a j g h pair :=
    (H.square _ a (C.scalar a) j g h pair).change identity_rat
      (free_bundle L free (a*j)) ((B.action (a*j)).over h)
      (detects_scalar R.points ev a _ (R.realizes _))
      (bundleTransition L (times_mul a j))

def torsion : ThetaLabels B (H.transitions free) X₀ where
  label := H.label
  inj := H.inj
  killed := H.killed
  onto := H.onto
  over a j x y e := H.lifts _ a (C.scalar a) j x y (by rw [map_nsmul,map_one]; exact e)

def pulls : ThetaPulls C ev (H.torsion free) where
  points := R.points
  f u _ _ := R.f u
  realizes u _ _ := R.realizes u
  iso := R.levelIso
  graph := H.graph
  lifts := H.lifts
  square := H.square

def functorial : SquareClass.Functorial C
    (q.cechLevels D van et free B (H.transitions free) (H.torsion free))
    (evaluationTower D eq free zero van).evaluation ev :=
  (H.pulls free).functorial q D van et free eq zero

end ThetaCorrespondence

end
end ACSP.Arithmetic.HamiltonSplit

