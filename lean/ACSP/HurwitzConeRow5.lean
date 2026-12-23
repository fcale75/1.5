import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 5 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row5case0 : search 5 0 = true := by decide +kernel
theorem row5case1 : search 5 1 = true := by decide +kernel
theorem row5case2 : search 5 2 = true := by decide +kernel
theorem row5case3 : search 5 3 = true := by decide +kernel
theorem row5case4 : search 5 4 = true := by decide +kernel
theorem row5case5 : search 5 5 = true := by decide +kernel

theorem verified5 : ∀ l, search 5 l = true := by
  intro l
  fin_cases l
  · exact row5case0
  · exact row5case1
  · exact row5case2
  · exact row5case3
  · exact row5case4
  · exact row5case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
