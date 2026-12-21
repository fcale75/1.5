import ACSP.HamiltonCechLevels
import ACSP.HamiltonIntegralPullback
import ACSP.OddEvaluationLevels

/-! # Pullback of the evaluation sequence at finite levels

For an endomorphism f scaling the bundle by a², a rigidified
identification induces maps on the bundles and on the cohomology
with the ideal of the origin. Equivariance for the theta action
on ordinary cohomology follows from the square of bundle maps.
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

variable (labels : ThetaLabels B P X₀)

variable (U : PointedTower D L van) {u : AddMonoid.End X₀} {a : OddIndex}

variable {D van B P}

structure FinitePull (labels : ThetaLabels B P X₀) (U : PointedTower D L van)
    (u : AddMonoid.End X₀) (a : OddIndex) where
  f : X ⟶ X
  onBundle : ∀ j, OddCohomology.bundle L j ⟶
    (Scheme.Modules.pushforward f.left).obj (OddCohomology.bundle L (a*j))
  onIdeal : ∀ j, U.middle j →ₗ[k] U.middle (a*j)
  rigid : ∀ j c, onIdeal j ((U.ev j).ι c) = (U.ev (a*j)).ι c
  over : ∀ j x, (U.ev (a*j)).π (onIdeal j x) =
    pullFirstOver (Over.w f) D D (van (a*j)) (onBundle j) ((U.ev j).π x)
  graph : ∀ j, ThetaExtension.Symmetry.Pullback (B.S j) (B.S (a*j))
  lifts : ∀ j x y, u (labels.label (a*j) y) = labels.label j x →
    (graph j).Over x.toMul y.toMul
  square : ∀ j g h, (g,h) ∈ (graph j).graph →
    ∃ sq : (B.action (a*j)).translate h ≫ f.left = f.left ≫ (B.action j).translate g,
      (B.action j).lift g ≫ (Scheme.Modules.pushforward ((B.action j).translate g)).map
          (onBundle j) = onBundle j ≫ pushLift sq ((B.action (a*j)).lift h)

namespace FinitePull
variable {labels U} (R : FinitePull labels U u a)

def ordinary (j : OddIndex) : OddCohomology.H D L j →ₗ[k] OddCohomology.H D L (a*j) :=
  pullFirstOver (Over.w R.f) D D (van (a*j)) (R.onBundle j)

omit [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k] in
theorem intertwine (j : OddIndex) (g : B.T j) (h : B.T (a*j))
    (pair : (g,h) ∈ (R.graph j).graph) (x : OddCohomology.H D L j) :
    R.ordinary j ((B.action j).operator D (van j) g x) =
      (B.action (a*j)).operator D (van (a*j)) h (R.ordinary j x) := by
  obtain ⟨sq,e⟩ := R.square j g h pair
  exact ThetaLinearization.operator_pull D D (van j) (van (a*j)) (R.onBundle j)
    (Over.w R.f) (B.action j) (B.action (a*j)) g h sq e x

def classes (j : OddIndex) : space D L van j →ₗ[k] space D L van (a*j) :=
  (identify D L van et free (a*j)).toLinearMap.comp
    ((R.ordinary j).comp (identify D L van et free j).symm.toLinearMap)

theorem classes_apply (j : OddIndex) (x : OddCohomology.H D L j) :
    R.classes et free j (identify D L van et free j x) =
      identify D L van et free (a*j) (R.ordinary j x) := by
  simp only [classes,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem classes_action (j : OddIndex) (g : B.T j) (h : B.T (a*j))
    (pair : (g,h) ∈ (R.graph j).graph) (x : space D L van j) :
    R.classes et free j ((B.level D van et free j).ρ g x) =
      (B.level D van et free (a*j)).ρ h (R.classes et free j x) := by
  obtain ⟨z,rfl⟩ := (identify D L van et free j).surjective x
  unfold Lifts.level
  erw [ThetaLinearization.level_action,R.classes_apply,R.classes_apply,
    ThetaLinearization.level_action,R.intertwine j g h pair]

end FinitePull

end
end ACSP.Arithmetic.HamiltonSplit

