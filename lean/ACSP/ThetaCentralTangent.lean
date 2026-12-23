import ACSP.ShiftRadicalSquare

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

/-- The universal lift commutes with the lift at x over the dual numbers. -/
def centralTangent (x : D.R →ₐ[k] DualNumber k) : Prop :=
  let a := TrivSqZeroExt.fstHom k k k
  let r := shiftLeft C D line t a x
  let s := shiftRight C D line t a
  Map.square s r r s

theorem dual_finite (k : Type) [Field k] : FiniteDimensional k (DualNumber k) := by
  let j : DualNumber k →ₗ[k] k × k :=
    { toFun := fun x => (x.fst,x.snd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective j (fun _ _ h => h)

theorem distinct_of_no_central_tangent
    (test : ∀ x : D.R →ₐ[k] DualNumber k, centralTangent C D line t x →
      x = (Algebra.ofId k (DualNumber k)).comp D.origin)
    {z : (R₂)ˣ} (hz : Ratio C D line t z) :
    Cartier.distinctCharacters z.val := by
  have : FiniteDimensional k (DualNumber k) := dual_finite k
  apply Cartier.distinct_of_first_order D.origin
  intro f df zero
  apply Cartier.variation_trivial D.origin f df.leibniz
  apply test
  apply radical_square C D line t (TrivSqZeroExt.fstHom k k k) _ hz
  unfold Cartier.character
  rw [Cartier.variation_product,zero,map_zero,mul_zero,add_zero]
  congr 2

end
end ACSP.Inversion.UniversalShift
