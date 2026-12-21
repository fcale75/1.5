import ACSP.HamiltonUniversalLift
import ACSP.PolarPairingCharacters

/-! # First-order characters of the initial polarization kernel -/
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

abbrev picardKernel :=
  @UniversalShift.PicardIdentity k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line

abbrev relativePolarization (f : X ⟶ Y) :=
  @UniversalShift.Classifies k _ G.initialSpace _ Y _ G.line f

variable [IsLocalRing coord.R]

omit [CharP k 2] [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k] in
theorem kernel_of_relative (p : G.relativePolarization φ) : G.picardKernel coord :=
  @UniversalShift.identity_of_classifies k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line _ p

abbrev detectsFirstOrder (h : G.picardKernel coord) :=
  @UniversalShift.Separates k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line (inferInstanceAs (IsCommMonObj X)) _ _ _ _ h

include q M in
theorem lift_of_characters (ranks : FinitePolarizationRanks φ G)
    (only : Subsingleton (coord.R →ₐ[k] k))
    (h : G.picardKernel coord) (sep : G.detectsFirstOrder coord h) :
    ∃ t : G.universalLift coord, G.perfectLift coord t := by
  obtain ⟨t⟩ := @UniversalShift.exists_lift k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line _ h
  have pos : 0 < finrank k ((G.levels q M).level 1).space :=
    (ranks.positive 1).trans_eq (G.toLevel q M 1).finrank_eq
  let V := ((G.levels q M).level 1).space
  have : FiniteDimensional k V := Module.finite_of_finrank_pos pos
  let n := finrank k V
  have ne : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  let basis : Basis (Fin n) k V := Module.finBasis k V
  let j := G.initialIdentification q M
  exact ⟨t,(@UniversalShift.separates_iff k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line
    (inferInstanceAs (IsCommMonObj X)) _ _ _ _ h _ _ _ j _ _ _ ne basis _ only t).mp sep⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
