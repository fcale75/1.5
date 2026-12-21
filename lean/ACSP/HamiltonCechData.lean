import ACSP.GroupSchemeOrigin
import ACSP.HamiltonCechRanks

/-! # Cohomological inputs on the full quotient -/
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

variable (eq : OddCohomology.identityPoint X (IsLocalRing.closedPoint k) = o)
    (zero : ∀ j, Subsingleton Γ(OddCohomology.bundle L j,⊤))

variable {B P labels}
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀} (R : PullbackClasses C ev L)



structure CechData (X : Over (Spec (CommRingCat.of k))) [GrpObj X] (L : X.left.Modules) where
  cover : Atlas X.left (inverseMap X) (OddCohomology.identityPoint X (IsLocalRing.closedPoint k))
  odd : LocalFrameMap.oddEtale X
  line : LocalFrameMap.locallyFreeOne L
  affine : ∀ j, affineAcyclic (OddCohomology.bundle L j)
  hzero : ∀ j, Subsingleton Γ(OddCohomology.bundle L j,⊤)

namespace CechData
variable (G : CechData X L) (M : PicardModel C ev L)

def levels := M.levels q G.cover G.affine G.odd G.line

def pulls : SquareClass.Functorial C (G.levels q M)
    (evaluationTower G.cover rfl G.line G.hzero G.affine).evaluation ev :=
  M.functorial q G.cover G.affine G.odd G.line rfl G.hzero

variable {R₀ : Type} [CommRing R₀] [Algebra k R₀] (emb : (R₀ →ₐ[k] k) ↪ X₀)

def degrees : Prop :=
  ∀ j : OddIndex, FiniteDimensional k (OddCohomology.H G.cover L j) ∧
    KernelDegree emb (j.n^2) (Module.finrank k (OddCohomology.H G.cover L j))

theorem ranks (r : G.degrees emb) : (G.levels q M).RiemannRoch emb :=
  (M.ranks_iff q G.cover G.affine G.odd G.line emb).mpr r

end CechData

end
end ACSP.Arithmetic.HamiltonSplit

