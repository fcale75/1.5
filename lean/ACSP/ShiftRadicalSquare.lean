import ACSP.ShiftPairingOrigin

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : LocalFrameMap.locallyFreeOne C.L)
local notation "R₂" => D.R ⊗[k] D.R
local notation "orig" => productMap D.origin D.origin
local notation "van" => C.scalarAcyclic line D.R
local notation "van₂" => C.scalarAcyclic line (R₂)
local notation "pt" => Subtype.val (universal D)
set_option maxHeartbeats 4000000



variable (t : Lift C D line)
variable [IsCommMonObj C.overSpace] [CharP k 2] [AlgebraicGeometry.IsIntegral C.X]
    [IsProper C.p] {A : Type} [CommRing A] [Algebra k A]
    (a : A →ₐ[k] k) (x : D.R →ₐ[k] A)
local notation "B" => A ⊗[k] D.R
local notation "o" => productMap a D.origin
local notation "h" => C.scalarAcyclic line (B)

abbrev shiftLeft :=
  specialized C D line t o h ((includeLeft : A →ₐ[k] B).comp x)

abbrev shiftRight :=
  specialized C D line t o h includeRight

/-- A point whose character agrees with the identity acts by a bundle
map commuting with the entire kernel, before taking cohomology. -/
theorem radical_square [FiniteDimensional k A] {z : (R₂)ˣ} (hz : Ratio C D line t z)
    (eq : Cartier.character z.val x =
      Cartier.character z.val ((Algebra.ofId k A).comp D.origin)) :
    Map.square (shiftRight C D line t a) (shiftLeft C D line t a x)
      (shiftLeft C D line t a x) (shiftRight C D line t a) := by
  apply specialized_square C D line t o h _ _ hz
  have w : (includeLeft : A →ₐ[k] B).comp ((Algebra.ofId k A).comp D.origin) =
      (Algebra.ofId k (B)).comp D.origin := by
    ext u
    exact (includeLeft : A →ₐ[k] B).commutes (D.origin u)
  unfold Cartier.character at eq
  rw [w] at eq
  exact eq

end
end ACSP.Inversion.UniversalShift
