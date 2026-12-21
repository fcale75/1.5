import ACSP.HamiltonPointedPull

/-! # Functoriality of the evaluation extension from finite pullbacks -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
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
    [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : LocalFrameMap.oddEtale X) (free : LocalFrameMap.locallyFreeOne L)
    (B : Lifts L) (P : B.Graphs)

set_option maxHeartbeats 1000000

variable (labels : ThetaLabels B P X₀)

variable (U : PointedTower D L van) {u : AddMonoid.End X₀} {a : OddIndex}

variable {D van B P labels U}
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} (C : SquareClass O A)
    (ev : O →+* AddMonoid.End X₀)

/-- The composition identity compares elements in levels (ab)j and a(bj).
The indices coincide by associativity. -/
structure FiniteAction (labels : ThetaLabels B P X₀) (U : PointedTower D L van) where
  pull : ∀ (u : O) (a : OddIndex), C.scales u a → FinitePull labels U (ev u) a
  scalar : ∀ (a : OddIndex) (h : C.scales (a.n • (1 : O)) a) j x,
    (pull _ a h).onIdeal j x = U.changeLevel j (a*j) (a.divides j) x
  compose : ∀ (u v : O) (a b : OddIndex) hu hv huv j x,
    HEq ((pull (v*u) (a*b) huv).onIdeal j x)
      ((pull u a hu).onIdeal (b*j) ((pull v b hv).onIdeal j x))

namespace FiniteAction
variable {C ev} (G : FiniteAction C ev labels U)

omit [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k] in
theorem insert_eq {i l : OddIndex} (e : i = l) {x : U.middle i} {y : U.middle l}
    (h : HEq x y) : U.insert i x = U.insert l y := by
  subst l
  rw [eq_of_heq h]

def functorial : SquareClass.Functorial C (q.cechLevels D van et free B P labels)
    U.evaluation ev where
  pull u a h := (G.pull u a h).integral q et free
  transition := by
    intro a h j z
    obtain ⟨x,rfl⟩ := (U.atLevel et free j).surjective z
    erw [FinitePull.integral_apply,G.scalar,U.insert_change,U.atLevel_val]
  comp := by
    intro u v a b hu hv huv j z
    obtain ⟨x,rfl⟩ := (U.atLevel et free j).surjective z
    erw [FinitePull.integral_apply]
    change _ = (((G.pull u a hu).integral q et free).middle (b*j)
      ((G.pull v b hv).middle et free j (U.atLevel et free j x))).val
    erw [(G.pull v b hv).middle_apply et free j x,(G.pull u a hu).integral_apply q et free (b*j)]
    exact insert_eq (_root_.mul_assoc a b j) (G.compose u v a b hu hv huv j x)

end FiniteAction

end
end ACSP.Arithmetic.HamiltonSplit

