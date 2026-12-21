import ACSP.HamiltonFixedAction

/-! # The integral inverse acting on the line bundle -/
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
variable {n : ℕ} (small : SmallLevel S (Hamilton.action b ha hb d) O n)
local notation "Λ" => Arithmetic.lattice δ (LocalGroups.Box.level (Choices.box S))

omit [CharP k 2] [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
  [IsAlgClosed k] in
theorem integral_valid (g : Δ) (hg : (δ) g.val ∈ S.box.level) :
    (S.denominators Δ).valid g 1 := by
  change S.Clears ((δ) g.val)⁻¹ 1
  rw [← map_inv]
  exact Choices.box_clears _ (by rw [map_inv]; exact S.box.level.inv_mem hg)

theorem inverse_value (g : Λ) :
    ((tests.units small g)⁻¹).val.val = (α) g.val⁻¹ := by
  rw [← map_inv,OddTateTests.units_apply]
  rfl

include pol in
theorem inverse_scales (g : Λ) :
    C.scales ((tests.units small g)⁻¹).val 1 :=
  C.at_isometry ha hb b _ 1 _ ((inverse_value ha hb b tests small g).trans
    (one_smul ℕ _).symm) e pol

omit [CharP k 2] [IsCommMonObj X] in
theorem inverse_map (u : Oˣ) :
    (M.f u.val).left ≫ (M.f (u⁻¹).val).left = 𝟙 X.left := by
  refine (detects_product M.points ev u.val (u⁻¹).val _ _ _
    (M.realizes _) (M.realizes _) (M.realizes _)).trans ?_
  rw [Units.inv_mul]
  apply detect M.points (M.f 1) (𝟙 X)
  intro z
  rw [M.realizes,map_one,Category.comp_id]
  rfl

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
