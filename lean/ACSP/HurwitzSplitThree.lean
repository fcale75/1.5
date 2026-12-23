import ACSP.HurwitzSplitMatrices

/-! # The two split matrices act by the coordinate formula at 3 -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

open Words Presentation LevelSpace
open scoped commutatorElement

set_option maxHeartbeats 1000000 in
theorem matches_split3 (w : Gen) : MatchesTransform w (split3 w) := by
  intro u v _ _
  cases w <;> apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [outputPair,act,split3,Formula.transform,vectorOfPoint,
      fromBlocks_mulVec,ZMod.natCast_mod] <;> ring

end
end ACSP.Hurwitz.FiniteModel
