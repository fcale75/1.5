import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 1 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row1case0 : search 1 0 = true := by decide +kernel
theorem row1case1 : search 1 1 = true := by decide +kernel
theorem row1case2 : search 1 2 = true := by decide +kernel
theorem row1case3 : search 1 3 = true := by decide +kernel
theorem row1case4 : search 1 4 = true := by decide +kernel
theorem row1case5 : search 1 5 = true := by decide +kernel

theorem verified1 : ∀ l, search 1 l = true := by
  intro l
  fin_cases l
  · exact row1case0
  · exact row1case1
  · exact row1case2
  · exact row1case3
  · exact row1case4
  · exact row1case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
