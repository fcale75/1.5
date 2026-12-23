import ACSP.ThetaRestrictionDescent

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


/-- With the separating family, it remains to compare the two
trivializations on the cover over the dual numbers. -/
theorem distinct_of_invariant_comparison
    [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]
    (sep : D.separatingFamily C.L)
    (inv : ∀ (L : (CategoryTheory.Limits.prod C.overSpace Y).left.Modules) (M : C.X.Modules),
      LocalFrameMap.locallyFreeOne L → LocalFrameMap.locallyFreeOne M →
      KernelCoordinates.comparison (φ := φ) C.L L M →
      ∀ x : D.R →ₐ[k] DualNumber k, centralTangent C D line t x →
        D.invariantComparison L (change x ≫ D.inclusionMap))
    {z : (R₂)ˣ} (hz : Ratio C D line t z) :
    Cartier.distinctCharacters z.val := by
  obtain ⟨L,M,l,m,pair,det⟩ := sep
  apply distinct_of_no_central_tangent C D line t _ hz
  intro x hx
  exact det x (D.invariant_descends L _ l (inv L M l m pair x hx))

end
end ACSP.Inversion.UniversalShift
