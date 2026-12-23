import ACSP.HurwitzCanonicalMotion
import ACSP.HurwitzFromSteinberg

/-! # Ranks and the nontrivial action on both cubic summands -/
namespace ACSP.Hurwitz.Arithmetic
open ACSP.Arithmetic Sp Multiplier Words FiniteModel LevelSpace LocalOrder
noncomputable section

structure FirstActions : Prop where
  rank₃ : binaryRank gammaThree = 28
  rank₅ : binaryRank gammaFive = 128
  move₃ : CubicMotion canonicalThree 3 BinaryClosure
  move₅ : CubicMotion canonicalFive 5 BinaryClosure

set_option maxHeartbeats 3600000 in
theorem first_actions (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (transfer : OddTransfer)
    (cover : HoroballCover)
    (three : Splits (GroupSp (Fin 3) (ZMod 3)))
    (five : Splits (GroupSp (Fin 3) (ZMod 5))) : FirstActions := by
  obtain ⟨a,b⟩ := ranks_from_splitting central spectral transfer cover three five
  have inputs := transfer.arithmetic central spectral
  exact ⟨a,b,motion_three inputs cover (three.vanishes _),
    motion_five inputs cover (five.vanishes _)⟩

end
end ACSP.Hurwitz.Arithmetic
