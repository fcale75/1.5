import ACSP.HamiltonBundleAction
import ACSP.OddPointDetection
import ACSP.OddRigidComposition

/-! # Independent choices of rigidified pullbacks suffice

The endomorphisms agree with the given ring action on geometric points.
Properness and integrality then give all composition identities on
the rigidified powers, including those for multiplication by integers.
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

variable (Y : OriginData D L) {u : AddMonoid.End X₀} {a : OddIndex}

variable {D B P labels Y}
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} (C : SquareClass O A)
    (ev : O →+* AddMonoid.End X₀)


structure RealizedPulls (labels : ThetaLabels B P X₀) (Y : OriginData D L) where
  points : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  pull : ∀ (u : O) (a : OddIndex), C.scales u a → BundlePull labels Y (ev u) a
  realizes : ∀ u a h, OddCohomology.realizes points ev u (pull u a h).f
  iso : ∀ u a h j, ∃ i : (Scheme.Modules.pullback (pull u a h).f.left).obj
      (OddCohomology.bundle L j) ≅ OddCohomology.bundle L (a*j),
    (pull u a h).onBundle j = alongSection i

namespace RealizedPulls
variable {C ev} (R : RealizedPulls C ev labels Y)

def action : BundleAction C ev labels Y where
  pull := R.pull
  times_eq a h := detects_scalar R.points ev a _ (R.realizes _ a h)
  scalar a h j := Y.rigid_scalar free a ((R.pull _ a h).rigid j)
    (detects_scalar R.points ev a _ (R.realizes _ a h))
  comp_eq u v a b hu hv huv :=
    detects_product R.points ev u v _ _ _ (R.realizes u a hu) (R.realizes v b hv)
      (R.realizes (v*u) (a*b) huv)
  compose u v a b hu hv huv j :=
    Y.rigid_composite free ((R.pull v b hv).rigid j) ((R.pull u a hu).rigid (b*j))
      ((R.pull (v*u) (a*b) huv).rigid j) (R.iso (v*u) (a*b) huv j)
      (detects_product R.points ev u v _ _ _ (R.realizes u a hu) (R.realizes v b hv)
        (R.realizes (v*u) (a*b) huv)) (_root_.mul_assoc a b j).symm

def functorial : SquareClass.Functorial C (q.cechLevels D van et free B P labels)
    (Y.tower van).evaluation ev :=
  (R.action free).functorial q van et free

end RealizedPulls

end
end ACSP.Arithmetic.HamiltonSplit

