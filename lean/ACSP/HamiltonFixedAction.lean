import ACSP.HamiltonFixedPull
import ACSP.HamiltonCechData
import ACSP.HamiltonEvaluationPull

/-! # A Hamilton element of denominator one acts by its integral inverse -/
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
    {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]

set_option maxHeartbeats 3000000
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀} 
open Inversion.Integrality Module
namespace CechData
variable (G : CechData X L) (M : PicardModel C ev L)
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B₀ : QuaternionModel F D} {d : I → Fˣ}
    (ha : B₀.a = -1) (hb : B₀.b = -1) (b : Basis J' ℚ F)
    {S : Choices B₀ d} (tests : OddTateTests S (Hamilton.action b ha hb d) O)
    (e : ℕ) (pol : C.polar C.L = (2^e : ℕ) • polarization b d)
local notation "α" => Hamilton.action b ha hb d
local notation "Δ" => domain O α
local notation "P₀" => SquareClass.evaluation ha hb b tests C e pol (G.pulls q M)
local notation "U" => evaluationTower G.cover rfl G.line G.hzero G.affine

theorem fixed_action (g : Δ) (v : (S.denominators Δ).valid g 1)
    (u : O) (hu : u.val = (α) g.val⁻¹) (scale : C.scales u 1) :
    ((P₀).action.middle g).toLinearMap =
      (M.fixedLift G.cover G.affine G.line rfl G.hzero u scale).action G.line G.affine := by
  have eq₁ : u = SquareClass.cleared ha hb b tests g 1 v := by
    apply Subtype.ext
    change u.val = (1 : OddIndex).n • (α) g.val⁻¹
    rw [OddIndex.n_one,one_smul,hu]
  subst u
  apply LinearMap.ext
  intro z
  obtain ⟨j,hj⟩ := (P₀).middle.cover z
  let x : (U).part j := ⟨z,hj⟩
  exact ((P₀).middle.action_eq v j x).trans
    (M.fixed_pull q G.cover G.affine G.odd G.line rfl G.hzero _ scale j x)

end CechData
end
end ACSP.Arithmetic.HamiltonSplit

