import ACSP.OddOriginPull
import ACSP.HamiltonFinitePull

/-! # Finite pullbacks from maps of rigidified bundles -/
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

variable (labels : ThetaLabels B P X₀)

variable (Y : OriginData D L) {u : AddMonoid.End X₀} {a : OddIndex}

variable {D B P}

structure BundlePull (labels : ThetaLabels B P X₀) (Y : OriginData D L)
    (u : AddMonoid.End X₀) (a : OddIndex) where
  f : X ⟶ X
  onBundle : ∀ j, OddCohomology.bundle L j ⟶
    (Scheme.Modules.pushforward f.left).obj (OddCohomology.bundle L (a*j))
  rigid : ∀ j, (Y.point j).Rigid (Y.point (a*j)) (onBundle j)
  graph : ∀ j, ThetaExtension.Symmetry.Pullback (B.S j) (B.S (a*j))
  lifts : ∀ j x y, u (labels.label (a*j) y) = labels.label j x →
    (graph j).Over x.toMul y.toMul
  square : ∀ j g h, (g,h) ∈ (graph j).graph →
    ∃ sq : (B.action (a*j)).translate h ≫ f.left = f.left ≫ (B.action j).translate g,
      (B.action j).lift g ≫ (Scheme.Modules.pushforward ((B.action j).translate g)).map
          (onBundle j) = onBundle j ≫ pushLift sq ((B.action (a*j)).lift h)

namespace BundlePull
variable {labels Y} (R : BundlePull labels Y u a)

def finite : FinitePull labels (Y.tower van) u a where
  f := R.f
  onBundle := R.onBundle
  onIdeal j := Y.pullIdeal (Over.w R.f) (R.rigid j)
  rigid j := (R.rigid j).connect (Over.w R.f) (Y.acyclic (a*j))
  over j := (R.rigid j).forget (Over.w R.f) (Y.acyclic (a*j)) (van (a*j))
  graph := R.graph
  lifts := R.lifts
  square := R.square

end BundlePull

end
end ACSP.Arithmetic.HamiltonSplit

