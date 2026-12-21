import ACSP.HamiltonEvaluationMaps
import ACSP.HamiltonProductActions
import ACSP.OddFirstAction

/-! # The action of the integral inversion on sections of the first factor -/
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

set_option maxHeartbeats 4000000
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

variable [CharZero D] {P : Type} [AddCommGroup P] {inc₁ : P →+ X₀}
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] {i : Y ⟶ X} [IsMonHom i] {N : Y.left.Modules}
    {w : Y.left} (E : Atlas Y.left (inverseMap Y) w)
    (ey : OddCohomology.identityPoint Y (IsLocalRing.closedPoint k) = w)
    (slice : SliceBundle M.points inc₁ i L N)
    {p : X ⟶ Y} [IsMonHom p] {split : i ≫ p = 𝟙 Y}
    {kill : ∀ x, M.points (.ofAdd (inc₁ x)) ≫ p = 1}
    {D₁ : LocalFunctions.FirstBundle k P} {basis : BasisAtZero Y.hom N E}
    (K : slice.ChartProduct p split kill E (D₁.functions.value D₁.M) basis)

variable (t : AddMonoid.End X₀)
    (proj : ∀ z, M.points (.ofAdd z) ≫ p ≫ i = M.points (.ofAdd (z - t z)))
    (idem : ∀ z, t (t z) = t z)
    (fixed : ∀ x, t (inc₁ x) = inc₁ x)
    (onto : ∀ z, ∃ x, inc₁ x = t z)

variable (reg : RegularAlong X.hom
    (fun x => (sliceAt M.points inc₁ i x).left basis.basePoint) D₁.functions)

include proj idem fixed onto reg in
omit [IsMonHom i] in
theorem negative_product (j : I) (c : Δ) (hc : c.val⁻¹ = inversion B₀ d * B₀.pointAt d j)
    (u : O) (hu : u.val = (α) (inversion B₀ d * B₀.pointAt d j))
    (act : ∀ z, M.points (.ofAdd z) ≫ M.f u = M.points (.ofAdd (z - (t z + t z)))) :
    ∃ (a : P → kˣ) (h : D₁.functions.RegularChange (LocalFunctions.pullFrame D₁.M Neg.neg) D₁.M a),
      ∀ z y, (P₀).action.classes c (G.ordinaryProduct q M E slice K z y).val =
        (G.ordinaryProduct q M E slice K z (D₁.liftNegative h y)).val := by
  have vc : (S.denominators Δ).valid c 1 := by
    change S.Clears ((FiniteIsometries.diagonal B₀ d) c.val)⁻¹ 1
    rw [← map_inv,hc]
    exact S.first_clear j
  have a : u.val = (α) c.val⁻¹ := by rw [hc,hu]
  have sc : C.scales u 1 :=
    C.at_isometry ha hb b _ 1 u (a.trans (one_smul ℕ _).symm) e pol
  let F₀ := M.fixedLift G.cover G.affine G.line rfl G.hzero u sc
  have comp (x : (U).Total) : (P₀).action.classes c ((U).project x) =
      (U).project (F₀.action G.line G.affine x) := by
    have h := G.fixed_action q M ha hb b tests e pol c vc u a sc
    exact ((P₀).action.over c x).symm.trans
      (congrArg (U).project (LinearMap.congr_fun h x))
  exact K.first_action G.cover G.line G.affine reg t proj onto idem fixed (M.f u) act
    F₀ ((P₀).action.classes c).toLinearMap comp

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
