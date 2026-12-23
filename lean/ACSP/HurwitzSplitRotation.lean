import ACSP.HurwitzReversedExchange

/-! # The rotation relation at the two primes -/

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

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem exchange3 :
    split3 false ^ 4 * split3 true ^ 3 =
      reversedExchange (ZMod 3) * (split3 true ^ 3 * split3 false ^ 4) := by
  apply Subtype.ext
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem exchange5 :
    split5 false ^ 4 * split5 true ^ 3 =
      reversedExchange (ZMod 5) * (split5 true ^ 3 * split5 false ^ 4) := by
  apply Subtype.ext
  decide +kernel

end
end ACSP.Hurwitz.FiniteModel
