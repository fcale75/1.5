import ACSP.HamiltonBothProducts
import ACSP.OddTensorChart

/-! # The two ordinary cohomology identities for an external tensor product -/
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

variable [CharZero D] (t : AddMonoid.End X₀)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] {i : Y ⟶ X} [IsMonHom i] {N : Y.left.Modules}
    {w : Y.left} (E : Atlas Y.left (inverseMap Y) w)
    (ey : OddCohomology.identityPoint Y (IsLocalRing.closedPoint k) = w)
    (slice : SliceBundle M.points t.range.subtype i L N)
    {p : X ⟶ Y} [IsMonHom p] {split : i ≫ p = 𝟙 Y}
    {kill : ∀ x, M.points (.ofAdd (t.range.subtype x)) ≫ p = 1}
    {D₁ : LocalFunctions.FirstBundle k t.range} (basis : BasisAtZero Y.hom N E)
    (atPt : basis.point ≫ (E.affine w).fromSpec = OddCohomology.identityPoint Y)
    (factor : FirstFactor M.points t.range.subtype p L N D₁)
    (proj : ∀ z, M.points (.ofAdd z) ≫ p ≫ i = M.points (.ofAdd (z - t z)))
    (idem : ∀ z, t (t z) = t z)

include proj idem ey atPt factor in
theorem tensor_actions (j : I) (r : (P₀).action.Δ) (hr : r.val = B₀.pointAt d j)
    (u : O) (hu : u.val = (α) (inversion B₀ d * B₀.pointAt d j))
    (act : ∀ z, M.points (.ofAdd z) ≫ M.f u = M.points (.ofAdd (z - (t z + t z)))) :
    ∃ K : slice.ChartProduct p split kill E (D₁.functions.value D₁.M) basis,
      G.ProductActions q M E slice K (act := (P₀).action) r
        (r⁻¹ * FactorThetaSections.minus ha hb b (P := (P₀))) := by
  have fixed (x : t.range) : t x.val = x.val := by
    obtain ⟨x,z,rfl⟩ := x
    exact idem z
  let K := factor.chart E basis slice atPt split kill
  exact ⟨K,G.both_products q M ha hb b tests e pol E ey slice K t proj idem fixed
    (fun z => ⟨⟨t z,z,rfl⟩,rfl⟩) (factor.regular_slice E basis atPt) j r hr u hu act⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
