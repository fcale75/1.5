import ACSP.HurwitzOddNormalizer

/-! # Theorem hur-exact for the two projective Hurwitz towers

The only hypotheses are those of the first-level dimension theorem.
The two normalizing similitudes are constructed in the proof.
-/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open ACSP.Arithmetic Sp Multiplier Words FiniteModel LevelSpace
noncomputable section

set_option maxHeartbeats 4200000 in
theorem hur_exact (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (transfer : OddTransfer)
    (cover : HoroballCover)
    (three : Splits (GroupSp (Fin 3) (ZMod 3)))
    (five : Splits (GroupSp (Fin 3) (ZMod 5)))
    (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (3^j)) = 28 * 27^(j-1) ∧
    binaryRank (gamma (5^j)) = 126 * 125^(j-1) + 2 := by
  refine projective_powers central spectral transfer cover three five ?_ j pos
  intro A p inst large cases
  obtain ⟨b⟩ := PrimeScalar.exists_of_prime cases
  exact has_normalizer (transfer.arithmetic central spectral) cover A large b

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
