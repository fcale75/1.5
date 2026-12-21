import ACSP.HamiltonMatchedLifts
import ACSP.ThetaSquareExists

/-! # The theta correspondence from the action of translations on points -/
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



def onVariety (B : Lifts L) (j : OddIndex) (g : B.T j) : X ⟶ X :=
  Over.homMk ((B.action j).translate g) ((B.action j).over g)

structure GeometricLifts (B : Lifts L) where
  label : ∀ j, Additive (B.K j) →+ X₀
  inj : ∀ j, Function.Injective (label j)
  killed : ∀ j x, j.n^2 • label j x = 0
  onto : ∀ (j : OddIndex) x, j.n^2 • x = 0 → ∃ y, label j y = x
  translate : ∀ j (g : B.T j) (x : X₀),
    R.points (.ofAdd x) ≫ onVariety B j g =
      R.points (.ofAdd (x + label j (Additive.ofMul ((B.C j).q g))))
  symm : ∀ u a r j g h, LiftSquare (R.f u).left (alongSection (R.levelIso u a r j))
      ((B.action j).lift g) ((B.action (a*j)).lift h) →
    LiftSquare (R.f u).left (alongSection (R.levelIso u a r j))
      ((B.action j).lift ((B.S j).s g)) ((B.action (a*j)).lift ((B.S (a*j)).s h))

namespace GeometricLifts
variable {R} (H : GeometricLifts R B)

omit [CharP k 2] [IsCommMonObj X] in
theorem square {u : O} {j l : OddIndex} (g : B.T j) (h : B.T l)
    (e : ev u (H.label l (Additive.ofMul ((B.C l).q h))) =
      H.label j (Additive.ofMul ((B.C j).q g))) :
    (B.action l).translate h ≫ (R.f u).left = (R.f u).left ≫ (B.action j).translate g := by
  apply OddCohomology.detect R.points (onVariety B l h ≫ R.f u) (R.f u ≫ onVariety B j g)
  intro x
  rw [← Category.assoc,H.translate,R.realizes u,← Category.assoc,R.realizes u,H.translate,
    map_add,e]

def matched : MatchedLifts R B where
  label := H.label
  inj := H.inj
  killed := H.killed
  onto := H.onto
  symm := H.symm
  lift u a r j x y e g hg := by
    let h := (B.S (a*j)).lift y.toMul
    have hy : (B.C (a*j)).q h = y.toMul := (B.S (a*j)).projects _
    have sq := H.square (u := u) g h (by rw [hy,hg]; exact e)
    obtain ⟨v,⟨hv,hv'⟩,_⟩ := (B.action j).unique_match (B.action (a*j)) identity_rat
      (free_bundle L free (a*j)) (R.levelIso u a r j) g h sq
    exact ⟨v,hv.trans hy,hv'⟩

end GeometricLifts

end
end ACSP.Arithmetic.HamiltonSplit

