import ACSP.HurwitzDirectionsThree

/-! # Six explicit conjugating words at 5 -/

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

def paths5 : Fin 6 → List Gen :=
  ![[true],
    [true,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,false,false],
    [],
    [true,false,true,false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,false],
    [true,true,true,true,true,false,true,false,true,false,true,true],
    [false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,false,false]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem reach5 : ReachSix split5 paths5 := by
  intro i
  fin_cases i <;> decide +kernel

end
end ACSP.Hurwitz.FiniteModel
