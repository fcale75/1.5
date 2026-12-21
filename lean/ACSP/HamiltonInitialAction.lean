import ACSP.HamiltonInitialMap
import ACSP.OddInitialRestriction

/-! # The level-one formula for a Hamilton isometry with denominator one -/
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

set_option maxHeartbeats 3800000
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

local notation "δ" => FiniteIsometries.diagonal B₀ d
open Scheme.Modules

theorem initial_action (g : Δ) (v : (S.denominators Δ).valid g 1)
    (u : O) (hu : u.val = (α) g.val⁻¹) (scale : C.scales u 1)
    (i : (pullback (M.f u).left).obj L ≅ L) :
    ∃ c : k, ∀ z : ((G.levels q M).level 1).space, (P₀).action.classes g z.val =
      ((G.initialIdentification q M).symm (c •
        (G.initialMap (M.f u) i).pull (G.initialIdentification q M z))).val := by
  let F₀ := M.fixedLift G.cover G.affine G.line rfl G.hzero u scale
  have comp (x : (U).Total) : (P₀).action.classes g ((U).project x) =
      (U).project (F₀.action G.line G.affine x) := by
    have h := G.fixed_action q M ha hb b tests e pol g v u hu scale
    exact ((P₀).action.over g x).symm.trans
      (congrArg (U).project (LinearMap.congr_fun h x))
  exact F₀.on_space G.line G.affine ((P₀).action.classes g).toLinearMap comp G.odd i

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
