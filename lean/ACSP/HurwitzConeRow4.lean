import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 4 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row4case0 : search 4 0 = true := by decide +kernel
theorem row4case1 : search 4 1 = true := by decide +kernel
theorem row4case2 : search 4 2 = true := by decide +kernel
theorem row4case3 : search 4 3 = true := by decide +kernel
theorem row4case4 : search 4 4 = true := by decide +kernel
theorem row4case5 : search 4 5 = true := by decide +kernel

theorem verified4 : ∀ l, search 4 l = true := by
  intro l
  fin_cases l
  · exact row4case0
  · exact row4case1
  · exact row4case2
  · exact row4case3
  · exact row4case4
  · exact row4case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
