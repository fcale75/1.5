import ACSP.HurwitzQuaternionIndex
import ACSP.HurwitzOrderFormula

/-! # The quaternion subgroups in SL₂ over the fields of three and five elements -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]
open Matrix

namespace Extension
variable {p : E →* G} (X : Extension p k)

include X
set_option maxHeartbeats 1400000

theorem plane_three (f : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) : Lifts p f := by
  let i : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![0,-1;1,0],by decide +kernel⟩
  let j : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![1,1;1,2],by decide +kernel⟩
  let t : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![1,2;0,1],by decide +kernel⟩
  apply X.quaternion_index f _ i j t
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (i*i)*t = t*(i*i)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · refine ⟨3,by decide,?_⟩
    refine (SymplecticCount.special_order (F := ZMod 3)).trans ?_
    rw [Nat.card_zmod]
    decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem plane_five (f : SpecialLinearGroup (Fin 2) (ZMod 5) →* G) : Lifts p f := by
  let i : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![0,-1;1,0],by decide +kernel⟩
  let j : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![2,0;0,3],by decide +kernel⟩
  let t : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![3,3;4,1],by decide +kernel⟩
  apply X.quaternion_index f _ i j t
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (i*i)*t = t*(i*i)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · refine ⟨15,by decide,?_⟩
    refine (SymplecticCount.special_order (F := ZMod 5)).trans ?_
    rw [Nat.card_zmod]
    decide

end Extension
end
end ACSP.Hurwitz.Multiplier
