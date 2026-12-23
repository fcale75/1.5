import ACSP.OddTowerSplitChart
import ACSP.OddTowerRestriction

/-! # The quaternionic plane gives the ordinary symplectic block

The second entry of each split row is weighted by the corresponding
Gram coefficient. These weights are unchanged on the summand. -/
namespace ACSP.Hermitian.QuaternionModel
open Sp Matrix SplitUnitary Module
open scoped Matrix
noncomputable section

section
variable {I J P D : Type*} [Field P] [Ring D] [StarRing D] [Algebra P D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : QuaternionModel P D)
    (d : I → Pˣ) (δ : D ≃ₐ[P] Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))

theorem shear_first {U : Matrix I I P} (hu : U.IsSymm) (x : I → D) (r : Fin 2) (i : I) :
    δ (((B.standardRows d δ adj).equiv (upper U hu)).val x i) r 0 =
      δ (x i) r 0 + (U *ᵥ (fun j => (d j).val * δ (x j) r 1)) i := by
  rw [split_left]
  change (fromBlocks 1 U 0 1 *ᵥ (B.standardRows d δ adj).rows x r) (.inl i) = _
  rw [fromBlocks_mulVec,one_mulVec]
  change SplitUnitary.row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) x r (.inl i) +
    (U *ᵥ (fun j => SplitUnitary.row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) x r (.inr j))) i = _
  simp only [row_left,row_right,AlgEquiv.coe_ringEquiv]

theorem shear_second {U : Matrix I I P} (hu : U.IsSymm) (x : I → D) (r : Fin 2) (i : I) :
    δ (((B.standardRows d δ adj).equiv (upper U hu)).val x i) r 1 = δ (x i) r 1 := by
  apply mul_left_cancel₀ (d i).ne_zero
  rw [split_right]
  change (fromBlocks 1 U 0 1 *ᵥ (B.standardRows d δ adj).rows x r) (.inr i) = _
  rw [fromBlocks_mulVec,zero_mulVec,one_mulVec,one_mulVec,zero_add]
  exact row_right δ.toRingEquiv d x r i

theorem shear_block (c : I ⊕ J → Pˣ) {U : Matrix I I P} (hu : U.IsSymm) :
    B.block c ((B.standardRows (c ∘ Sum.inl) δ adj).equiv (upper U hu)) =
      (B.standardRows c δ adj).equiv (upper (PlaneTest.pad J U) (PlaneTest.pad_symm J hu)) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  apply δ.injective
  ext r j
  cases i with
  | inl i =>
    change δ (((B.standardRows (c ∘ Sum.inl) δ adj).equiv (upper U hu)).val (x ∘ Sum.inl) i) r j = _
    fin_cases j
    · erw [shear_first,shear_first]
      rw [PlaneTest.pad,fromBlocks_mulVec,zero_mulVec,add_zero]
      rfl
    · erw [shear_second,shear_second]
      rfl
  | inr i =>
    change δ (x (.inr i)) r j = _
    fin_cases j
    · erw [shear_first]
      rw [PlaneTest.pad,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero]
      simp
    · erw [shear_second]
      rfl

end

namespace SplitAtPlace
variable {F D P I J : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (d : I ⊕ J → Fˣ) [Field P] (v : SplitAtPlace B P)

theorem on_shears : PlaneTest.OnShears (v.splitBlock d) := by
  intro U hu
  apply (v.rowsAt d).equiv.injective
  rw [splitBlock_apply]
  exact (B.localModel v.σ).shear_block v.δ v.adj (localDiagonal d v.σ) hu

end SplitAtPlace
end
end ACSP.Hermitian.QuaternionModel
