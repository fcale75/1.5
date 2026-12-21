import ACSP.HamiltonThetaPulls
import ACSP.OddBundlePowers

/-! # From the square class in the Picard group to all odd levels -/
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



theorem SquareClass.scalar (a : OddIndex) : C.scales (a.n • 1) a := by
  apply C.of_polar
  change (a.n • (1 : Matrix (I × J') (I × J') Rational))ᴴ * C.polar C.L *
    (a.n • (1 : Matrix (I × J') (I × J') Rational)) = _
  rw [Matrix.conjTranspose_nsmul,Matrix.conjTranspose_one,Matrix.smul_mul,_root_.one_mul,
    Matrix.mul_smul,_root_.mul_one,pow_two,mul_smul]

/-- The matrix order acts on the variety. The class of the pullback of L
is given by the action on twice the class of its symmetric square root. -/
structure PullbackClasses (L : X.left.Modules) where
  points : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  f : O → (X ⟶ X)
  realizes : ∀ u, OddCohomology.realizes points ev u (f u)
  same : ∀ u v, C.pull u (C.L+C.L) = C.pull v (C.L+C.L) →
    Nonempty ((Scheme.Modules.pullback (f u).left).obj L ≅
      (Scheme.Modules.pullback (f v).left).obj L)

namespace PullbackClasses
variable {C ev} (R : PullbackClasses C ev L)

def baseIso (u : O) (a : OddIndex) (h : C.scales u a) :
    (Scheme.Modules.pullback (R.f u).left).obj L ≅ OddCohomology.bundle L a := by
  have eq : C.pull u (C.L+C.L) = C.pull (a.n • 1) (C.L+C.L) :=
    h.trans (C.scalar a).symm
  have e := R.same u _ eq
  rw [detects_scalar R.points ev a _ (R.realizes _)] at e
  exact Classical.choice e

def levelIso (u : O) (a : OddIndex) (h : C.scales u a) (j : OddIndex) :
    (Scheme.Modules.pullback (R.f u).left).obj (OddCohomology.bundle L j) ≅
      OddCohomology.bundle L (a*j) :=
  powerIso (R.realizes u) (R.baseIso u a h) j

end PullbackClasses

end
end ACSP.Arithmetic.HamiltonSplit

