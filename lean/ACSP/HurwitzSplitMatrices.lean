import ACSP.HurwitzVerifiedColumns

/-! # The split symplectic matrices of the two generators

In each of the displayed matrices the first three entries of
a column are momenta. The last three are positions.
-/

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

def split3 : Gen → GroupSp (Fin 3) (ZMod 3)
  | false => ⟨fromBlocks
    !![0,0,2; 0,0,0; 2,0,0] !![0,0,0; 0,2,0; 0,0,0]
    !![1,0,0; 0,1,0; 0,0,1] !![0,0,2; 0,2,0; 2,0,0],
    SymplecticGroup.fromBlocks_mem_iff.mpr (by decide +kernel)⟩
  | true => ⟨fromBlocks
    !![0,0,1; 2,0,0; 1,0,0] !![0,2,1; 0,2,0; 0,0,0]
    !![0,0,0; 0,1,0; 2,1,0] !![0,0,1; 0,1,2; 1,1,2],
    SymplecticGroup.fromBlocks_mem_iff.mpr (by decide +kernel)⟩

def split5 : Gen → GroupSp (Fin 3) (ZMod 5)
  | false => ⟨fromBlocks
    !![0,0,4; 0,1,0; 4,0,0] !![1,0,0; 0,2,0; 0,0,1]
    !![2,0,0; 0,1,0; 0,0,2] !![0,0,2; 0,3,0; 2,0,0],
    SymplecticGroup.fromBlocks_mem_iff.mpr (by decide +kernel)⟩
  | true => ⟨fromBlocks
    !![1,4,1; 4,4,0; 1,0,0] !![0,4,1; 0,4,0; 0,0,0]
    !![0,0,0; 0,3,0; 2,3,0] !![0,0,1; 0,2,4; 1,2,3],
    SymplecticGroup.fromBlocks_mem_iff.mpr (by decide +kernel)⟩

end
end ACSP.Hurwitz.FiniteModel
