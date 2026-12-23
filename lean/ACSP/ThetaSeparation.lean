import ACSP.ComparisonInvariant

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
    [IsProper C.p] [IsLocalRing D.R]


/-- The commutator separates characters on the scheme kernel, provided
the comparison family separates tangent points. -/
theorem distinct_of_separating_family
    [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]
    (sep : D.separatingFamily C.L)
    {z : (R₂)ˣ} (hz : Ratio C D line t z) :
    Cartier.distinctCharacters z.val := by
  apply distinct_of_invariant_comparison C D line t sep _ hz
  rintro H M l m ⟨T⟩ x central
  exact comparison_invariant C D line t T l m central

end
end ACSP.Inversion.UniversalShift
