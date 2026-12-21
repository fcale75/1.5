import ACSP.HamiltonTorsionActions
import ACSP.OddCubeTranslations

/-! # Constructing the odd levels and their maps from one Picard class

The values of pullbacks of the bundle on all maps satisfy the theorem of
the cube. On the order they are the prescribed classes of the doubled root.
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



structure PicardModel (C : SquareClass O A) (ev : O →+* AddMonoid.End X₀)
    (L : X.left.Modules) where
  points : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  f : O → (X ⟶ X)
  realizes : ∀ u, OddCohomology.realizes points ev u (f u)
  pic : PicardValues L A
  agrees : ∀ u, pic.value (f u) = C.pull u (C.L+C.L)

namespace PicardModel
variable (M : PicardModel C ev L)

def classes : PullbackClasses C ev L where
  points := M.points
  f := M.f
  realizes := M.realizes
  same u v h := M.pic.same _ _ (by rw [M.agrees,M.agrees,h])

def translations : TranslationActions M.classes :=
  M.classes.translations free (fun j => M.pic.invariant M.points j)

def levels : TateLevels F I k (OddCohomology.Limit D L van) X₀ :=
  q.cechLevels D van et free ((M.translations free).lifts free)
    (((M.translations free).theta free).transitions free)
    (((M.translations free).theta free).torsion free)

theorem same : (M.levels q D van et free).q = q.component := rfl

def functorial : SquareClass.Functorial C (M.levels q D van et free)
    (evaluationTower D eq free zero van).evaluation ev :=
  (M.translations free).functorial q D van et free eq zero

end PicardModel

end
end ACSP.Arithmetic.HamiltonSplit

