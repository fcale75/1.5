import ACSP.OddInitialPullback
import ACSP.HamiltonFixedAction
import ACSP.HamiltonCechLift
import ACSP.FirstSpaceMaps

/-! # Pullback on the initial subspace of the odd tower

The matrix representing an arithmetic element g acts by pullback
along the endomorphism attached to the integral inverse of g. -/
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

def initialSpace : FirstSpace k where
  X := X.left
  p := X.hom
  L := L
  s := inverseMap X
  o := OddCohomology.identityPoint X (IsLocalRing.closedPoint k)
  D := G.cover
  van := affine_initial G.affine

def initialMap (f : X ⟶ X) (i : (pullback f.left).obj L ≅ L) :
    FirstSpace.Map G.initialSpace G.initialSpace :=
  ⟨f.left,Over.w f,alongSection i⟩

def initialIdentification : (((G.levels q M).level 1).space) ≃ₗ[k] G.initialSpace.H1 := (G.toInitial q M).symm

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
