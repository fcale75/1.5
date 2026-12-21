import ACSP.HamiltonChartFromOrdinary
import ACSP.HamiltonStableProduct
import ACSP.HamiltonNegativeProduct

/-! # Both Hamilton product actions from regularity on the first factor -/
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

include proj idem fixed onto reg ey in
theorem both_products (j : I) (r : (P₀).action.Δ) (hr : r.val = B₀.pointAt d j)
    (u : O) (hu : u.val = (α) (inversion B₀ d * B₀.pointAt d j))
    (act : ∀ z, M.points (.ofAdd z) ≫ M.f u = M.points (.ofAdd (z - (t z + t z)))) :
    G.ProductActions q M E slice K (act := (P₀).action) r
      (r⁻¹ * FactorThetaSections.minus ha hb b (P := (P₀))) := by
  let c := r⁻¹ * FactorThetaSections.minus ha hb b (P := (P₀))
  have hr' : r.val⁻¹ = B₀.pointAt d j := by rw [hr,point_inv]
  have hc : c.val⁻¹ = inversion B₀ d * B₀.pointAt d j := by
    have hinv : (inversion B₀ d)⁻¹ = inversion B₀ d := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      rfl
    change (r.val⁻¹ * inversion B₀ d)⁻¹ = _
    rw [_root_.mul_inv_rev,hinv,inv_inv,hr]
  have other (z : X₀) : M.points (.ofAdd z) ≫ M.f (-u) = M.points (.ofAdd ((t z + t z) - z)) := by
    have eq := M.realizes u z
    rw [act] at eq
    have hz : z - (t z + t z) = ev u z := congrArg Multiplicative.toAdd (M.points.injective eq)
    rw [M.realizes,map_neg]
    change M.points (.ofAdd (-(ev u z))) = _
    rw [← hz,neg_sub]
  exact ⟨G.stable_product q M ha hb b tests e pol E ey slice K t proj idem fixed onto j r hr' u hu other,
    G.negative_product q M ha hb b tests e pol E slice K t proj idem fixed onto reg j c hc u hu act⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
