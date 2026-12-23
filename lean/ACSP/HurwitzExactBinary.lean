import ACSP.HurwitzExact
import ACSP.HurwitzBinarySix

/-! # The exact ranks at every power of three and five without a multiplier hypothesis -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open ACSP.Arithmetic Sp Multiplier Words FiniteModel LevelSpace
noncomputable section

set_option maxHeartbeats 4100000 in
theorem binary_actions (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (transfer : OddTransfer)
    (cover : HoroballCover) : FirstActions := by
  have three := three_vanishes BinaryClosure
  have five := five_vanishes BinaryClosure
  obtain ⟨a,b⟩ := both_ranks central spectral transfer cover three five
  have inputs := transfer.arithmetic central spectral
  exact ⟨a,b,motion_three inputs cover three,motion_five inputs cover five⟩

set_option maxHeartbeats 4500000 in
theorem hurwitz_towers (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (transfer : OddTransfer)
    (cover : HoroballCover) (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (3^j)) = 28 * 27^(j-1) ∧
    binaryRank (gamma (5^j)) = 126 * 125^(j-1) + 2 := by
  have d := binary_actions central spectral transfer cover
  have ar := transfer.arithmetic central spectral
  obtain ⟨B⟩ := cubic_level cover ar.dense
  obtain ⟨u⟩ := PrimeScalar.exists_of_prime (p := 3) (.inl rfl)
  obtain ⟨v⟩ := PrimeScalar.exists_of_prime (p := 5) (.inr rfl)
  exact ⟨projective_three ar cover B d (has_normalizer ar cover B (by decide) u) j pos,
    projective_five ar cover B d (has_normalizer ar cover B (by decide) v) j pos⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
