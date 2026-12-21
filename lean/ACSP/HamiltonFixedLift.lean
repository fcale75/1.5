import ACSP.HamiltonIsometryIso
import ACSP.OddFixedLift
import ACSP.OddNormalizedPull

/-! # Isometries of the Picard class act at each odd level -/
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



namespace PicardModel
variable (M : PicardModel C ev L)

def fixedLift (u : O) (h : C.scales u 1) :
    (evaluationSheaf D eq free zero van).FixedLift (M.f u).left := by
  let i (j : OddIndex) : (Scheme.Modules.pullback (M.f u).left).obj
      (OddCohomology.bundle L j) ≅ OddCohomology.bundle L j :=
    M.classes.levelIso u 1 h j ≪≫
      eqToIso (congrArg (OddCohomology.bundle L) (_root_.one_mul j))
  have norm := fun j => normalized D eq free zero van (realizes_fixed (M.realizes u)) (i j)
  exact ⟨Over.w _,commutes_times (M.realizes u),
    fun j => PointImage.rescale X.hom (i j) (norm j).choose,fun j => (norm j).choose_spec⟩

end PicardModel
end
end ACSP.Arithmetic.HamiltonSplit

