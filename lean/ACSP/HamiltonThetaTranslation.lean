import ACSP.HamiltonKernelTranslation
import ACSP.HamiltonInitialAction
import ACSP.PositiveThetaRank

/-! # The projective theta matrix from translation on the product -/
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
variable {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (coord : KernelCoordinates φ) [IsLocalRing coord.R]
    (H : ThetaScheme φ)
    (R : ThetaScheme.BundleRealization coord H (G.initialIdentification q M))

variable (small : SmallLevel S (Hamilton.action b ha hb d) O (FiniteKernel.exponent k coord.R))

theorem theta_from_translation (ranks : FinitePolarizationRanks φ G)
    (center : H.scalarCentreAt (DualNumber k))
    (only : Subsingleton (coord.R →ₐ[k] k)) (P : R.single.ProductData)
    (tr : G.translates q M coord H R P) :
    ∃ n : ℕ, Nonempty (Fin n) ∧
      ∃ matrix : FactorProjectiveMatrix ha hb b coord tests small (P₀) (Fin n),
        ThetaScheme.MatrixTest coord matrix.theta.M.val := by
  have pos : 0 < finrank k ((G.levels q M).level 1).space :=
    (ranks.positive 1).trans_eq (G.toLevel q M 1).finrank_eq
  refine FactorProjectiveMatrix.of_maps ha hb b coord H tests small (P₀) pos R center
    (G.line_after_extension q M coord H R P) P.bijective (R.P.invertible _) ?_
  intro g hg
  let y : Arithmetic.lattice (δ) S.box.level := ⟨g.val,hg⟩
  let u := tests.units small y
  have eq : (u⁻¹).val.val = (α) g.val⁻¹ := inverse_value ha hb b tests small y
  have sc : C.scales (u⁻¹).val 1 := inverse_scales ha hb b tests e pol small y
  let i := M.isometryIso _ sc
  have level : ∃ a : O, (u⁻¹).val = 1 + (2^FiniteKernel.exponent k coord.R : ℕ) • a := by
    unfold u
    rw [← map_inv]
    exact tests.level small y⁻¹
  refine ⟨G.initialMap _ i,G.commutes_at_level q M coord H R P only tr u level i,?_⟩
  exact G.initial_action q M ha hb b tests e pol g (integral_valid ha hb b g hg)
    (u⁻¹).val eq sc i

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
