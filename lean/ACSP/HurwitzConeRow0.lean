import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 0 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row0case0 : search 0 0 = true := by decide +kernel
theorem row0case1 : search 0 1 = true := by decide +kernel
theorem row0case2 : search 0 2 = true := by decide +kernel
theorem row0case3 : search 0 3 = true := by decide +kernel
theorem row0case4 : search 0 4 = true := by decide +kernel
theorem row0case5 : search 0 5 = true := by decide +kernel

theorem verified0 : ∀ l, search 0 l = true := by
  intro l
  fin_cases l
  · exact row0case0
  · exact row0case1
  · exact row0case2
  · exact row0case3
  · exact row0case4
  · exact row0case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
