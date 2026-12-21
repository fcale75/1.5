import ACSP.HamiltonRestrictionAction
import ACSP.OddChartMaps

/-! # Both evaluation maps for the Hamilton action -/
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
theorem evaluation_maps (Q : (W₀).Square) (j : I) (r c : Δ) (hr : r.val⁻¹ = B₀.pointAt d j)
    (hc : c.val⁻¹ = inversion B₀ d * B₀.pointAt d j)
    (u : O) (hu : u.val = (α) (inversion B₀ d * B₀.pointAt d j))
    (reflect : i.left ≫ (M.f (-u)).left = inverseMap Y ≫ i.left)
    (fixed : i.left ≫ (M.f u).left = i.left) :
    ∃ (t : (V).Total →ₗ[k] (V).Total)
      (R : Inversion.Pull (U).evaluation (V).evaluation
        ((P₀).action.middle r).toLinearMap t)
      (J₀ : Inversion.Pull Q.seq (V).evaluation (W₀).onIdeal t)
      (base : (W₀).H ≃ₗ[k] firstCohomology Y.hom E N),
      (∀ z, inc E N slice.levels 1 (fromBase E N slice.levels 1 (base z)) = J₀.classes z) ∧
      R.classes = slice.atOrigin G.cover E G.affine ∧ Function.Surjective R.middle ∧
      ∀ z, R.middle (((P₀).action.middle c).toLinearMap z) = R.middle z := by
  have vr : (S.denominators Δ).valid r 1 := by
    change S.Clears ((FiniteIsometries.diagonal B₀ d) r.val)⁻¹ 1
    rw [← map_inv,hr]
    exact S.point_clear j
  have vc : (S.denominators Δ).valid c 1 := by
    change S.Clears ((FiniteIsometries.diagonal B₀ d) c.val)⁻¹ 1
    rw [← map_inv,hc]
    exact S.first_clear j
  have a : (-u).val = (α) r.val⁻¹ := by
    change -u.val = _
    rw [hu,map_mul,minus_one,neg_one_mul,neg_neg,hr]
  have b' : u.val = (α) c.val⁻¹ := by rw [hc,hu]
  have sc : C.scales u 1 :=
    C.at_isometry ha hb b _ 1 u (b'.trans (one_smul ℕ _).symm) e pol
  have sr : C.scales (-u) 1 :=
    C.at_isometry ha hb b _ 1 (-u) (a.trans (one_smul ℕ _).symm) e pol
  rw [G.fixed_action q M ha hb b tests e pol r vr (-u) a sr,
    G.fixed_action q M ha hb b tests e pol c vc u b' sc]
  exact K.both_maps G.cover rfl ey G.line G.hzero G.affine B₁ lin atPt idx only Q _ _ reflect fixed

end CechData
end
end ACSP.Arithmetic.HamiltonSplit

