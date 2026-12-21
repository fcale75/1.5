import ACSP.HamiltonThetaAutomorphism
import ACSP.HamiltonInitialAction
import ACSP.FactorThetaMaps
import ACSP.PositiveThetaRank

/-! # The theta matrix at level one from geometric data

No representation or comparison with the arithmetic action on
cohomology is assumed. The two required squares are between bundle
maps. Riemann–Roch ensures that the matrix has positive size. -/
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

theorem theta_from_sheaves (ranks : FinitePolarizationRanks φ G)
    (center : H.scalarCentreAt (DualNumber k))
    (lifts : G.liftsAutomorphisms q M coord H R) :
    ∃ n : ℕ, Nonempty (Fin n) ∧
      ∃ matrix : FactorThetaMatrix ha hb b coord H M.f tests small (P₀) (Fin n),
        ThetaScheme.MatrixTest coord matrix.M := by
  have pos : 0 < finrank k ((G.levels q M).level 1).space :=
    (ranks.positive 1).trans_eq (G.toLevel q M 1).finrank_eq
  refine FactorThetaMatrix.of_maps ha hb b coord H M.f tests small (P₀) pos R center ?_
  intro g hg
  let y : Arithmetic.lattice (δ) S.box.level := ⟨g.val,hg⟩
  let u := tests.units small y
  have eq : (u⁻¹).val.val = (α) g.val⁻¹ := inverse_value ha hb b tests small y
  have sc : C.scales (u⁻¹).val 1 := inverse_scales ha hb b tests e pol small y
  let i := M.isometryIso _ sc
  obtain ⟨l,act⟩ := G.lift_unit q M coord H R lifts u i
  refine ⟨l,G.initialMap _ i,act,?_⟩
  exact G.initial_action q M ha hb b tests e pol g (integral_valid ha hb b g hg)
    (u⁻¹).val eq sc i

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
