import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 7 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row7case0 : search 7 0 = true := by decide +kernel
theorem row7case1 : search 7 1 = true := by decide +kernel
theorem row7case2 : search 7 2 = true := by decide +kernel
theorem row7case3 : search 7 3 = true := by decide +kernel
theorem row7case4 : search 7 4 = true := by decide +kernel
theorem row7case5 : search 7 5 = true := by decide +kernel

theorem verified7 : ∀ l, search 7 l = true := by
  intro l
  fin_cases l
  · exact row7case0
  · exact row7case1
  · exact row7case2
  · exact row7case3
  · exact row7case4
  · exact row7case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
