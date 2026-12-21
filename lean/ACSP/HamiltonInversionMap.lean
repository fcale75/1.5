import ACSP.HamiltonPullbackClasses

/-! # The element minus one acts by inversion and commutes with every endomorphism -/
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



namespace PullbackClasses
omit [CharP k 2] [IsCommMonObj X] in
theorem minus_commutes (u : O) :
    (R.f (-1)).left ≫ (R.f u).left = (R.f u).left ≫ (R.f (-1)).left := by
  have h := detects_product R.points ev (-1) u _ _ _ (R.realizes _) (R.realizes _) (R.realizes _)
  have g := detects_product R.points ev u (-1) _ _ _ (R.realizes _) (R.realizes _) (R.realizes _)
  rw [h,g,mul_neg_one,neg_one_mul]

omit [CharP k 2] [IsCommMonObj X] in
theorem minus_iso : IsIso (R.f (-1)).left := by
  have h : (R.f (-1)).left ≫ (R.f (-1)).left = 𝟙 _ := by
    apply OddCohomology.detect R.points (R.f (-1) ≫ R.f (-1)) (𝟙 X)
    intro x
    rw [← Category.assoc,R.realizes,R.realizes,Category.comp_id,map_neg,map_one]
    change R.points (.ofAdd (- -x)) = _
    rw [neg_neg]
  exact ⟨_,h,h⟩

end PullbackClasses

end
end ACSP.Arithmetic.HamiltonSplit

