import ACSP.HamiltonBundlePull
import ACSP.HamiltonFiniteAction

/-! # The action on the evaluation sequence from rigidified bundle maps

Both the scalar identity and composition are tested on bundle
maps. Their counterparts on ideal cohomology follow by uniqueness
of the map on kernels and functoriality of first cohomology.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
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
    [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : LocalFrameMap.oddEtale X) (free : LocalFrameMap.locallyFreeOne L)
    (B : Lifts L) (P : B.Graphs)

set_option maxHeartbeats 1000000

variable (labels : ThetaLabels B P X₀)

variable (Y : OriginData D L) {u : AddMonoid.End X₀} {a : OddIndex}

variable {D B P labels Y}
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} (C : SquareClass O A)
    (ev : O →+* AddMonoid.End X₀)

structure BundleAction (labels : ThetaLabels B P X₀) (Y : OriginData D L) where
  pull : ∀ (u : O) (a : OddIndex), C.scales u a → BundlePull labels Y (ev u) a
  times_eq : ∀ (a : OddIndex) (h : C.scales (a.n • (1 : O)) a),
    (pull _ a h).f.left = times X a
  scalar : ∀ (a : OddIndex) (h : C.scales (a.n • (1 : O)) a) j,
    HEq ((pull _ a h).onBundle j) (bundleTransition L (times_mul a j))
  comp_eq : ∀ (u v : O) (a b : OddIndex) hu hv huv,
    (pull u a hu).f.left ≫ (pull v b hv).f.left = (pull (v*u) (a*b) huv).f.left
  compose : ∀ (u v : O) (a b : OddIndex) hu hv huv j,
    HEq (overComp (comp_eq u v a b hu hv huv) ((pull v b hv).onBundle j)
      ((pull u a hu).onBundle (b*j))) ((pull (v*u) (a*b) huv).onBundle j)

namespace BundleAction
variable {C ev} (G : BundleAction C ev labels Y)

def finite : FiniteAction C ev labels (Y.tower van) where
  pull u a h := (G.pull u a h).finite van
  scalar := by
    intro a h j x
    have e : ratio (a.divides j) = a := ratio_unique _ a rfl
    refine Y.pull_move (Over.w (G.pull _ a h).f) ((G.pull _ a h).rigid j) (a.divides j) ?_ ?_ x
    · rw [e,G.times_eq]
    · refine (G.scalar a h j).trans ?_
      have aux (d : OddIndex) (w : times X d ≫ times X j = times X (a*j)) (eq : d = a) :
          HEq (bundleTransition L (times_mul a j)) (bundleTransition L w) := by
        subst d
        rfl
      exact aux _ _ e
  compose u v a b hu hv huv j x :=
    Y.pull_composite (Over.w (G.pull v b hv).f) (Over.w (G.pull u a hu).f)
      (Over.w (G.pull (v*u) (a*b) huv).f) ((G.pull v b hv).rigid j)
      ((G.pull u a hu).rigid (b*j)) ((G.pull (v*u) (a*b) huv).rigid j)
      (G.comp_eq u v a b hu hv huv) (_root_.mul_assoc a b j) (G.compose u v a b hu hv huv j) x

def functorial : SquareClass.Functorial C (q.cechLevels D van et free B P labels)
    (Y.tower van).evaluation ev :=
  (G.finite van).functorial q et free

end BundleAction

end
end ACSP.Arithmetic.HamiltonSplit

