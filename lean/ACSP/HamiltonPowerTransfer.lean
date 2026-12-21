import ACSP.HamiltonCechData
import ACSP.TateSquareDivision
import ACSP.DeckMultiplication
import ACSP.DualThetaPairing

/-! # Commutators pulled back by multiplication -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical
open Sp Sp.Parameter IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}
    (G : CechData X L) (M : PicardModel C ev L)
set_option maxHeartbeats 2400000



namespace CechData
local notation "T₀" => G.levels q M

theorem scalar_diagonal (j : OddIndex) (c : kˣ) :
    (((T₀).level j).E.scalar c,((T₀).level (j*j)).E.scalar c) ∈
      ((T₀).transfer j j).graph.graph := by
  let r := C.scalar j
  let b := M.classes.levelIso _ j r j
  exact DeckValue.diagonal (Over.w (M.classes.f _)) (alongSection b) c.val

theorem lower_pair (j : OddIndex) (x y : PointGroup X₀ j)
    (u v : PointGroup X₀ (j*j))
    (hu : (j*j).n • u.toAdd.val = x.toAdd.val) (hv : j.n • v.toAdd.val = y.toAdd.val)
    {a : kˣ}
    (upper : ∃ g h : (motions M.points (j*j)).Pair (OddCohomology.bundle L (j*j)),
      g.x = u ∧ h.x = v^j.n ∧ g*h = Motions.Pair.scalarsIn a * (h*g)) :
    ((T₀).level j).Pairing x y a := by
  obtain ⟨g,h,hg,hh,he⟩ := upper
  have pair : ((T₀).level (j*j)).Pairing u (v^j.n) a :=
    OddLevel.one_pair (g := g) (h := h) hg hh he
  have p : j.n • (u^j.n).toAdd.val = x.toAdd.val := by
    rw [toAdd_pow,AddSubgroup.coe_nsmul,← mul_smul]
    exact hu
  exact ((T₀).transfer j j).pairing_down (G.scalar_diagonal q M j)
    (show Commute x y from mul_comm _ _)
    ((T₀).over j j (.ofMul x) (.ofMul (u^j.n)) p)
    ((T₀).over j j (.ofMul y) (.ofMul v) hv)
    (OddLevel.move_power (show Commute u v from mul_comm _ _) j.n pair)

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
