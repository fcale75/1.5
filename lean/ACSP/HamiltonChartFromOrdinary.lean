import ACSP.HamiltonEvaluationMaps
import ACSP.HamiltonProductActions
import ACSP.OddSplitComm
import ACSP.FactorThetaSections

/-! # A chart and the two ordinary product identities give all the required maps -/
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
local notation "V" => OriginData.tower slice.levels (SliceBundle.ChartProduct.complement K ey G.line G.hzero)

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from Y.left))]
    {phi : N ⟶ (Scheme.Modules.pushforward (inverseMap Y)).obj N}
    {over : inverseMap Y ≫ Y.hom = Y.hom} {inv : inverseMap Y ≫ inverseMap Y = 𝟙 _}
    (B₁ : SquareChart phi E over) (lin : Linearized phi inv)
    (atPt : B₁.point ≫ (E.affine w).fromSpec = OddCohomology.identityPoint Y)
    (idx : indexOne Y.hom N E) (only : OnlyOrigin Y.hom (inverseMap Y) w)
local notation "W₀" => geometricCover B₁ lin idx only

include atPt in
theorem chart_from_ordinary (et : LocalFrameMap.oddEtale Y)
    (Q : (W₀).Square) (j : I) (r : (P₀).action.Δ) (hr : r.val = B₀.pointAt d j)
    (u : O) (hu : u.val = (α) (inversion B₀ d * B₀.pointAt d j))
    (reflect : i.left ≫ (M.f (-u)).left = inverseMap Y ≫ i.left)
    (fixed : i.left ≫ (M.f u).left = i.left)
    (acts : G.ProductActions q M E slice K (act := (P₀).action) r
      (r⁻¹ * FactorThetaSections.minus ha hb b (P := (P₀)))) :
    ∃ (t : (V).Total →ₗ[k] (V).Total)
      (H : FactorRestriction (A := (P₀).action) r Q (V).evaluation t (G.levels q M) D₁.Y),
      H.FirstInversion (r⁻¹ * FactorThetaSections.minus ha hb b (P := (P₀))) ∧
      Nonempty (G.ChartComparison q M E slice H p split kill basis) := by
  let c : (P₀).action.Δ := r⁻¹ * FactorThetaSections.minus ha hb b (P := (P₀))
  have hr' : r.val⁻¹ = B₀.pointAt d j := by rw [hr,point_inv]
  have hc : c.val⁻¹ = inversion B₀ d * B₀.pointAt d j := by
    have hinv : (inversion B₀ d)⁻¹ = inversion B₀ d := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      rfl
    change (r.val⁻¹ * inversion B₀ d)⁻¹ = _
    rw [_root_.mul_inv_rev,hinv,inv_inv,hr]
  obtain ⟨t,R,J₀,base,incl,origin,_,fix⟩ :=
    G.evaluation_maps q M ha hb b tests e pol E ey slice K B₁ lin atPt idx only
      Q j r c hr' hc u hu reflect fixed
  let := comm_of_split split
  exact ⟨t,G.chart_actions q M E slice K et R J₀ base incl origin c acts fix⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit

