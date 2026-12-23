import ACSP.HurwitzSquareThree

/-! # Selected rows of the relation matrix at 3 with squared cubic twist -/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem testedSquareThree : testRows squareThree 28 rowsSquareThree = true := by decide +kernel

end ACSP.Hurwitz.Machine
