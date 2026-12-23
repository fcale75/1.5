import ACSP.ThetaSeparation
import ACSP.CechThetaDuality

namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj
open ProjectivePair.Cech UniversalShift
noncomputable section
set_option maxHeartbeats 4100000
variable {k : Type} [Field k] [CharP k 2]
    (C : FirstSpace k) [GrpObj C.overSpace] [IsCommMonObj C.overSpace]
    [IsProper C.p] [AlgebraicGeometry.IsIntegral C.X]
    (line : LocalFrameMap.locallyFreeOne C.L)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ) [IsLocalRing D.R]

variable [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]

theorem separates_of_family (sep : D.separatingFamily C.L)
    (h : PicardIdentity C D line) : Separates C D line h := by
  obtain ⟨t⟩ := exists_lift C D line h
  exact Cartier.distinctCharacters.injective _
    (distinct_of_separating_family C D line t sep (pairing_value C D line h t))

end
end ACSP.Inversion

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

variable [IsLocalRing coord.R] [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]

theorem detects_of_family (sep : coord.separatingFamily L)
    (h : G.picardKernel coord) : G.detectsFirstOrder coord h :=
  @separates_of_family k _ _ G.initialSpace
    (inferInstanceAs (GrpObj X)) (inferInstanceAs (IsCommMonObj X))
    (inferInstanceAs (IsProper X.hom)) (inferInstanceAs (AlgebraicGeometry.IsIntegral X.left))
    G.line Y _ φ (inferInstanceAs (IsMonHom φ)) coord
    (inferInstanceAs (IsLocalRing coord.R)) (inferInstanceAs (IsFinite φ.left))
    (inferInstanceAs (Flat φ.left)) (inferInstanceAs (Surjective φ.left)) sep h

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
