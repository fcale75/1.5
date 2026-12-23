import ACSP.HurwitzConeSearch

/-! # Ordered triangles at representative 3 -/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem row3case0 : search 3 0 = true := by decide +kernel
theorem row3case1 : search 3 1 = true := by decide +kernel
theorem row3case2 : search 3 2 = true := by decide +kernel
theorem row3case3 : search 3 3 = true := by decide +kernel
theorem row3case4 : search 3 4 = true := by decide +kernel
theorem row3case5 : search 3 5 = true := by decide +kernel

theorem verified3 : ∀ l, search 3 l = true := by
  intro l
  fin_cases l
  · exact row3case0
  · exact row3case1
  · exact row3case2
  · exact row3case3
  · exact row3case4
  · exact row3case5

end Tuple


end
end ACSP.Hurwitz.Arithmetic
