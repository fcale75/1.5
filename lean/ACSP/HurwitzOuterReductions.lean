import ACSP.HurwitzPlanePowers

/-! # The integral sign and two unipotents reduce to the prescribed blocks -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

def OuterImages {F : Type} [Field F] (r : Linear →* GroupSp (Fin 3) F)
    (a b : Linear) : Prop :=
  r outerSign = inclusion (firstSign * lastSign) ∧
  r a = axis 0 (minusUpper F) ∧ r b = axis 0 (plusLower F)

set_option maxHeartbeats 2200000 in
theorem outer_three :
    OuterImages (residue3.onLinear split3 reduce_three) bottomThree topThree := by
  refine ⟨?_,?_,?_⟩ <;> apply Subtype.ext <;> decide +kernel

set_option maxHeartbeats 2200000 in
theorem outer_five :
    OuterImages (residue5.onLinear split5 reduce_five) bottomFive topFive := by
  refine ⟨?_,?_,?_⟩ <;> apply Subtype.ext <;> decide +kernel

end
end ACSP.Hurwitz.Arithmetic
