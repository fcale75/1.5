import ACSP.ThetaDuality

/-! # The theta pairing on the kernel supplied by the closed dual -/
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

set_option maxHeartbeats 5500000
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀} 
open Inversion.Integrality Module
namespace CechData
variable (G : CechData X L) (M : PicardModel C ev L)
open Scheme.Modules
variable {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (coord : KernelCoordinates φ)

open Inversion.KernelCoordinates Inversion.ThetaScheme
local instance : GrpObj G.initialSpace.overSpace := inferInstanceAs (GrpObj X)
local instance : IsCommMonObj G.initialSpace.overSpace := inferInstanceAs (IsCommMonObj X)
local instance : AlgebraicGeometry.IsIntegral G.initialSpace.X :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral X.left)
local instance : IsProper G.initialSpace.p := inferInstanceAs (IsProper X.hom)


variable [IsLocalRing coord.R]
theorem detects_of_duality (duality : thetaDuality k) (ker : translationKernel L φ)
    (h : G.picardKernel coord) : G.detectsFirstOrder coord h :=
  @thetaDuality.separates k _ _ _ duality G.initialSpace
    (inferInstanceAs (GrpObj X)) (inferInstanceAs (IsCommMonObj X))
    (inferInstanceAs (IsProper X.hom)) (inferInstanceAs (AlgebraicGeometry.IsIntegral X.left))
    G.line Y _ φ (inferInstanceAs (IsMonHom φ)) coord _ ker h

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
