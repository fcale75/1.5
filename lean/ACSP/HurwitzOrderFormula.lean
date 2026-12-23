import ACSP.HurwitzDeterminantPairs

/-! # The relative order of Sp₆ and its three plane factors -/
namespace ACSP.Hurwitz.SymplecticCount
open Matrix Sp
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
local notation "I" => Fin n ⊕ Fin n
local notation "V" => Vec (Fin n) F
local notation "M" => Matrix I I F

theorem factor_order (q : ℕ) (hq : 0 < q) :
    frameNumber q 3 = q^6 * (q^2+1) * (q^4+q^2+1) * ((q^2-1)*q)^3 := by
  change ((q^6-1) * q^5) * (((q^4-1) * q^3) * (((q^2-1) * q^1) * 1)) = _
  have h₂ : 1 ≤ q^2 := pow_pos hq _
  have h₄ : 1 ≤ q^4 := pow_pos hq _
  have h₆ : 1 ≤ q^6 := pow_pos hq _
  zify [h₂,h₄,h₆]
  ring

theorem relative_order [Fintype F] : FiniteModel.Blocks.OrderFormula F := by
  unfold FiniteModel.Blocks.OrderFormula
  dsimp only
  rw [symplectic_order,special_order,← Nat.card_eq_fintype_card]
  exact factor_order _ Nat.card_pos

end
end ACSP.Hurwitz.SymplecticCount
