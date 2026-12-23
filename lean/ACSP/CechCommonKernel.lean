import ACSP.ThetaRatioTransport
import ACSP.ThetaPolarStabilizer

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
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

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


variable [IsLocalRing coord.R] {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {ψ : X ⟶ Z} [IsMonHom ψ] [IsFinite ψ.left] [Flat ψ.left] [Surjective ψ.left]

theorem detects_via_common_kernel (ker : translationKernel L φ) (other : translationKernel L ψ)
    (sep : (coord.retarget ker other).separatingFamily L)
    (h : G.picardKernel coord) : G.detectsFirstOrder coord h :=
  @UniversalShift.separates_via_common_kernel k _ G.initialSpace
    (inferInstanceAs (GrpObj X)) Y _ φ (inferInstanceAs (IsMonHom φ)) coord
    G.line Z _ ψ (inferInstanceAs (IsMonHom ψ)) (inferInstanceAs (IsCommMonObj X))
    (inferInstanceAs (IsLocalRing coord.R)) ker other _ (inferInstanceAs (AlgebraicGeometry.IsIntegral X.left))
    (inferInstanceAs (IsProper X.hom)) (inferInstanceAs (IsFinite ψ.left))
    (inferInstanceAs (Flat ψ.left)) (inferInstanceAs (Surjective ψ.left)) sep h

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
