import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 6 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row6case0 : search 6 0 = true := by decide +kernel
theorem row6case1 : search 6 1 = true := by decide +kernel
theorem row6case2 : search 6 2 = true := by decide +kernel
theorem row6case3 : search 6 3 = true := by decide +kernel
theorem row6case4 : search 6 4 = true := by decide +kernel
theorem row6case5 : search 6 5 = true := by decide +kernel

theorem verified6 : ∀ l, search 6 l = true := by
  intro l
  fin_cases l
  · exact row6case0
  · exact row6case1
  · exact row6case2
  · exact row6case3
  · exact row6case4
  · exact row6case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
