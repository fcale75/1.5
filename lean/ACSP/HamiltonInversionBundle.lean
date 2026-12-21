import ACSP.HamiltonInversionMap

/-! # The polar form gives an isomorphism above inversion at each odd level -/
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



theorem SquareClass.minus_scales (C : SquareClass O A) : C.scales (-1) 1 := by
  apply C.of_polar
  change (-1 : Matrix (I × J') (I × J') Rational)ᴴ * C.polar C.L * (-1) =
    (1 : ℕ)^2 • C.polar C.L
  rw [Matrix.conjTranspose_neg,Matrix.conjTranspose_one,neg_one_mul,mul_neg_one,neg_neg,
    one_pow,one_smul]

def PullbackClasses.minusBundle (j : OddIndex) :
    (Scheme.Modules.pullback (R.f (-1)).left).obj (OddCohomology.bundle L j) ≅
      OddCohomology.bundle L j :=
  R.levelIso (-1) 1 C.minus_scales j ≪≫
    eqToIso (congrArg (OddCohomology.bundle L) (_root_.one_mul j))

end
end ACSP.Arithmetic.HamiltonSplit

