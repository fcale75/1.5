import ACSP.ThetaScalarExtension
import ACSP.HamiltonKernelTranslation

/-! # The two actions on pulled back line bundles at level one -/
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
    (P : ThetaScheme.ProductAction coord H G.initialSpace)

open Inversion.KernelCoordinates

def coversTranslation : Prop :=
  let π : (G.initialSpace.overAlgebra coord.origin P.acyclic).overSpace ⟶ X :=
    (G.initialSpace.fromBase coord.origin P.acyclic).underlying
  let r := (G.initialSpace.fromScalars coord.origin P.acyclic).projection
  ∃ x : kernelPoints φ coord.R,
    (P.single.lift (H.sectionPoint coord)).underlying ≫ π = π * (r ≫ x.val)

def initialRealization : ThetaScheme.BundleRealization coord H (G.initialIdentification q M) :=
  P.realize (G.initialIdentification q M) G.line

def initialProduct : (G.initialRealization q M coord H P).single.ProductData := by
  have : AlgebraicGeometry.IsIntegral G.initialSpace.X :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral X.left)
  have : IsProper G.initialSpace.p := inferInstanceAs (IsProper X.hom)
  exact P.product (G.initialIdentification q M) G.line (e := OddCohomology.identityPoint X)
    (OddCohomology.identity_rat (X := X))

theorem initial_translation (tr : G.coversTranslation coord H P) :
    G.translates q M coord H (G.initialRealization q M coord H P)
      (G.initialProduct q M coord H P) := tr

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
