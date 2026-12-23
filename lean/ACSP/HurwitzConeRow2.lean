import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 2 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row2case0 : search 2 0 = true := by decide +kernel
theorem row2case1 : search 2 1 = true := by decide +kernel
theorem row2case2 : search 2 2 = true := by decide +kernel
theorem row2case3 : search 2 3 = true := by decide +kernel
theorem row2case4 : search 2 4 = true := by decide +kernel
theorem row2case5 : search 2 5 = true := by decide +kernel

theorem verified2 : ∀ l, search 2 l = true := by
  intro l
  fin_cases l
  · exact row2case0
  · exact row2case1
  · exact row2case2
  · exact row2case3
  · exact row2case4
  · exact row2case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
