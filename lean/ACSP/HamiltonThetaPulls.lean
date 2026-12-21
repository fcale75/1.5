import ACSP.HamiltonRigidAction
import ACSP.OddNormalizedPull

/-! # Removing the choice of trivializations from the pullback hypotheses -/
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
    {O : Subring (Matrix (I × J') (I × J') Rational)} (C : SquareClass O A)
    (ev : O →+* AddMonoid.End X₀)



structure ThetaPulls (labels : ThetaLabels B P X₀) where
  points : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  f : ∀ (u : O) (a : OddIndex), C.scales u a → (X ⟶ X)
  realizes : ∀ u a h, OddCohomology.realizes points ev u (f u a h)
  iso : ∀ u a h j, (Scheme.Modules.pullback (f u a h).left).obj
      (OddCohomology.bundle L j) ≅ OddCohomology.bundle L (a*j)
  graph : ∀ (u : O) (a : OddIndex), C.scales u a → ∀ j,
    ThetaExtension.Symmetry.Pullback (B.S j) (B.S (a*j))
  lifts : ∀ u a r j x y, ev u (labels.label (a*j) y) = labels.label j x →
    (graph u a r j).Over x.toMul y.toMul
  square : ∀ u a r j g h, (g,h) ∈ (graph u a r j).graph →
    ∃ sq : (B.action (a*j)).translate h ≫ (f u a r).left =
        (f u a r).left ≫ (B.action j).translate g,
      (B.action j).lift g ≫ (Scheme.Modules.pushforward ((B.action j).translate g)).map
        (alongSection (iso u a r j)) =
      alongSection (iso u a r j) ≫ pushLift sq ((B.action (a*j)).lift h)

namespace ThetaPulls
variable {C ev} (R : ThetaPulls C ev labels)

def realized : RealizedPulls C ev labels (evaluationSheaf D eq free zero van) := by
  choose c hc using fun u a r j =>
    normalized D eq free zero van (realizes_fixed (R.realizes u a r)) (R.iso u a r j)
  refine {
    points := R.points
    pull := fun u a r => {
      f := R.f u a r
      onBundle := fun j => alongSection (PointImage.rescale X.hom (R.iso u a r j) (c u a r j))
      rigid := hc u a r
      graph := R.graph u a r
      lifts := R.lifts u a r
      square := ?_ }
    realizes := R.realizes
    iso := fun u a r j => ⟨PointImage.rescale X.hom (R.iso u a r j) (c u a r j),rfl⟩ }
  intro j g h pair
  obtain ⟨sq,w⟩ := R.square u a r j g h pair
  exact ⟨sq,PointImage.rescale_square (R.iso u a r j) (c u a r j)
    ((B.action j).over g) _ _ w⟩

def functorial : SquareClass.Functorial C (q.cechLevels D van et free B P labels)
    (evaluationTower D eq free zero van).evaluation ev :=
  (R.realized D van free eq zero).functorial q van et free

end ThetaPulls

end
end ACSP.Arithmetic.HamiltonSplit

