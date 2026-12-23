import ACSP.HurwitzBothRanks
import ACSP.HurwitzBinaryMultiplier

/-! # The two dimensions with only finite groups in the multiplier hypothesis -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open ACSP.Arithmetic Sp Multiplier Words FiniteModel LevelSpace
noncomputable section

set_option maxHeartbeats 3000000 in
theorem ranks_from_splitting (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (transfer : OddTransfer)
    (cover : HoroballCover)
    (three : Splits (GroupSp (Fin 3) (ZMod 3)))
    (five : Splits (GroupSp (Fin 3) (ZMod 5))) :
    binaryRank gammaThree = 28 ∧ binaryRank gammaFive = 128 :=
  both_ranks central spectral transfer cover (three.vanishes _) (five.vanishes _)

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
