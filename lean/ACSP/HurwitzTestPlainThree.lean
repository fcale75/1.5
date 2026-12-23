import ACSP.HurwitzPlainThree

/-! # Selected rows of the relation matrix at 3 with trivial twist -/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem testedPlainThree : testRows plainThree 28 rowsPlainThree = true := by decide +kernel

end ACSP.Hurwitz.Machine
