import ACSP.HurwitzSplitOrderMatrix
import ACSP.HurwitzPresentationTheorem

/-! # Reducing the quaternionic generators at three and five -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F
local notation "I₆" => Fin 3 ⊕ Fin 3
local notation "M₆" => Matrix I₆ I₆ F
local notation "M₀" => Matrix (Fin 3) (Fin 3) order
open FiniteModel Words Sp

def residue3 : Splitting (ZMod 3) := ⟨1,1,2,by decide,by decide⟩
def residue5 : Splitting (ZMod 5) := ⟨2,0,3,by decide,by decide⟩

def generatorLift : Gen → Linear
  | false => lifts.a
  | true => lifts.b

theorem lift_a : project (generatorLift false) = generators.a := by
  rw [generatorLift,Thirteen.a,Thirteen.d,map_mul,map_mul,map_mul,map_inv,map_inv]
  rfl

theorem lift_b : project (generatorLift true) = generators.b := by
  rw [generatorLift,Thirteen.b,map_mul,map_mul,map_pow]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem reduce_three (w : Gen) : residue3.six (generatorLift w) = (split3 w).val := by
  cases w <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem reduce_five (w : Gen) : residue5.six (generatorLift w) = (split5 w).val := by
  cases w <;> decide +kernel

end
end ACSP.Hurwitz.Arithmetic
