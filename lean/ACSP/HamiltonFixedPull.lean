import ACSP.HamiltonFixedLift
import ACSP.OddFixedComparison

/-! # At scale one the Hamilton action is the rigidified action on the ideal -/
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

set_option maxHeartbeats 2800000

variable (labels : ThetaLabels B P X₀)

variable (eq : identityPoint X (IsLocalRing.closedPoint k) = o)
    (zero : ∀ j, Subsingleton Γ(OddCohomology.bundle L j,⊤))

variable {B P labels}
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀} (R : PullbackClasses C ev L)




namespace PicardModel
variable (M : PicardModel C ev L)
local notation "U" => evaluationTower D eq free zero van

theorem fixed_pull (u : O) (h : C.scales u 1) (j : OddIndex)
    (x : (U).part j) :
    (((M.functorial q D van et free eq zero).pull u 1 h).middle j x).val =
      (M.fixedLift D van free eq zero u h).action free van x.val := by
  obtain ⟨z,rfl⟩ := ((U).atLevel et free j).surjective x
  let R := (((M.translations free).theta free).pulls free).realized D van free eq zero
  let H := R.pull u 1 h
  exact ((H.finite van).integral_apply q et free j z).trans
    ((M.fixedLift D van free eq zero u h).compare free van (_root_.one_mul j) (H.rigid j) z)

end PicardModel
end
end ACSP.Arithmetic.HamiltonSplit

