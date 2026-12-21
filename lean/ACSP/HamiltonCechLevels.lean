import ACSP.OddCohomologyTheta
import ACSP.HamiltonTateQuotient

/-! # The Tate levels of Theorem A from the geometric direct limit

The input on points identifies the quotient of the theta group at j
with the points killed by j² and specifies which lifts lie over one
another. All maps between cohomology spaces are defined by pullback.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField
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

structure ThetaLabels (B : Lifts L) (P : B.Graphs) (X₀ : Type) [AddCommGroup X₀] where
  label : ∀ j, Additive (B.K j) →+ X₀
  inj : ∀ j, Function.Injective (label j)
  killed : ∀ j x, j.n^2 • label j x = 0
  onto : ∀ (j : OddIndex) x, j.n^2 • x = 0 → ∃ y, label j y = x
  over : ∀ (a j : OddIndex) x y, a.n • label (a*j) y = label j x →
    (P.graph a j).Over x.toMul y.toMul

def TateQuotient.cechLevels (labels : ThetaLabels B P X₀) :
    TateLevels F I k (OddCohomology.Limit D L van) X₀ where
  q := q.component
  van v m e := (q.component_zero v m).mpr e
  level := B.level D van et free
  torsion j := ⟨labels.label j,labels.inj j,labels.killed j,labels.onto j⟩
  cover := B.exhaust D van et free
  transfer := B.transfer D van et free P
  over := labels.over

theorem TateQuotient.cechLevels_same (labels : ThetaLabels B P X₀) :
    (q.cechLevels D van et free B P labels).q = q.component := rfl

end
end ACSP.Arithmetic.HamiltonSplit

