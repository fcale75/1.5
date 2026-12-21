import ACSP.HamiltonPicardPullbacks
import ACSP.HamiltonKernelRanks

/-! # Transferring the Riemann–Roch formula from finite cohomology to the tower -/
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

def identifyLevel (j : OddIndex) :
    OddCohomology.H D L j ≃ₗ[k] ((M.levels q D van et free).level j).space :=
  OddCohomology.identify D L van et free j

variable {R₀ : Type} [CommRing R₀] [Algebra k R₀] (emb : (R₀ →ₐ[k] k) ↪ X₀)

theorem ranks_iff : (M.levels q D van et free).RiemannRoch emb ↔
    ∀ j : OddIndex, FiniteDimensional k (OddCohomology.H D L j) ∧
      KernelDegree emb (j.n^2) (Module.finrank k (OddCohomology.H D L j)) := by
  unfold TateLevels.RiemannRoch
  apply forall_congr'
  intro j
  let e := M.identifyLevel q D van et free j
  rw [e.finrank_eq]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,r⟩
  · rintro ⟨h,r⟩
    exact ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,r⟩

end PicardModel

end
end ACSP.Arithmetic.HamiltonSplit

