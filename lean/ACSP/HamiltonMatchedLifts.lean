import ACSP.HamiltonThetaCorrespondence
import ACSP.ThetaCompatiblePairs

/-! # Theta correspondences from existence of lifts and symmetry -/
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



structure MatchedLifts (B : Lifts L) where
  label : ∀ j, Additive (B.K j) →+ X₀
  inj : ∀ j, Function.Injective (label j)
  killed : ∀ j x, j.n^2 • label j x = 0
  onto : ∀ (j : OddIndex) x, j.n^2 • x = 0 → ∃ y, label j y = x
  lift : ∀ (u : O) (a : OddIndex) (r : C.scales u a) j x y, ev u (label (a*j) y) = label j x →
    ∀ g, (B.C j).q g = x.toMul → ∃ h, (B.C (a*j)).q h = y.toMul ∧
      LiftSquare (R.f u).left (alongSection (R.levelIso u a r j))
        ((B.action j).lift g) ((B.action (a*j)).lift h)
  symm : ∀ u a r j g h, LiftSquare (R.f u).left (alongSection (R.levelIso u a r j))
      ((B.action j).lift g) ((B.action (a*j)).lift h) →
    LiftSquare (R.f u).left (alongSection (R.levelIso u a r j))
      ((B.action j).lift ((B.S j).s g)) ((B.action (a*j)).lift ((B.S (a*j)).s h))

namespace MatchedLifts
variable {R} (M : MatchedLifts R B)

def correspondence : ThetaCorrespondence R B where
  label := M.label
  inj := M.inj
  killed := M.killed
  onto := M.onto
  graph u a r j := (B.action j).correspondence (B.action (a*j)) (R.levelIso u a r j)
    identity_rat (free_bundle L free (a*j)) (B.S j) (B.S (a*j)) (M.symm u a r j)
  lifts := M.lift
  square _ _ _ _ _ _ pair := pair

end MatchedLifts

end
end ACSP.Arithmetic.HamiltonSplit

