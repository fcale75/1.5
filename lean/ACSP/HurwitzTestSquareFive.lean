import ACSP.HurwitzSquareFive

/-! # Selected rows of the relation matrix at 5 with squared cubic twist -/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem part0 : checkPart squareFive 252 rowsSquareFive 0 16 = true := by decide +kernel
private theorem part16 : checkPart squareFive 252 rowsSquareFive 16 16 = true := by decide +kernel
private theorem part32 : checkPart squareFive 252 rowsSquareFive 32 16 = true := by decide +kernel
private theorem part48 : checkPart squareFive 252 rowsSquareFive 48 16 = true := by decide +kernel
private theorem part64 : checkPart squareFive 252 rowsSquareFive 64 16 = true := by decide +kernel
private theorem part80 : checkPart squareFive 252 rowsSquareFive 80 16 = true := by decide +kernel
private theorem part96 : checkPart squareFive 252 rowsSquareFive 96 16 = true := by decide +kernel
private theorem part112 : checkPart squareFive 252 rowsSquareFive 112 16 = true := by decide +kernel
private theorem part128 : checkPart squareFive 252 rowsSquareFive 128 16 = true := by decide +kernel
private theorem part144 : checkPart squareFive 252 rowsSquareFive 144 16 = true := by decide +kernel
private theorem part160 : checkPart squareFive 252 rowsSquareFive 160 16 = true := by decide +kernel
private theorem part176 : checkPart squareFive 252 rowsSquareFive 176 16 = true := by decide +kernel
private theorem part192 : checkPart squareFive 252 rowsSquareFive 192 16 = true := by decide +kernel
private theorem part208 : checkPart squareFive 252 rowsSquareFive 208 16 = true := by decide +kernel
private theorem part224 : checkPart squareFive 252 rowsSquareFive 224 16 = true := by decide +kernel
private theorem part240 : checkPart squareFive 252 rowsSquareFive 240 16 = true := by decide +kernel
private theorem part256 : checkPart squareFive 252 rowsSquareFive 256 16 = true := by decide +kernel
private theorem part272 : checkPart squareFive 252 rowsSquareFive 272 16 = true := by decide +kernel
private theorem part288 : checkPart squareFive 252 rowsSquareFive 288 16 = true := by decide +kernel
private theorem part304 : checkPart squareFive 252 rowsSquareFive 304 16 = true := by decide +kernel
private theorem part320 : checkPart squareFive 252 rowsSquareFive 320 16 = true := by decide +kernel
private theorem part336 : checkPart squareFive 252 rowsSquareFive 336 16 = true := by decide +kernel
private theorem part352 : checkPart squareFive 252 rowsSquareFive 352 16 = true := by decide +kernel
private theorem part368 : checkPart squareFive 252 rowsSquareFive 368 16 = true := by decide +kernel
private theorem part384 : checkPart squareFive 252 rowsSquareFive 384 16 = true := by decide +kernel
private theorem part400 : checkPart squareFive 252 rowsSquareFive 400 16 = true := by decide +kernel
private theorem part416 : checkPart squareFive 252 rowsSquareFive 416 16 = true := by decide +kernel
private theorem part432 : checkPart squareFive 252 rowsSquareFive 432 16 = true := by decide +kernel
private theorem part448 : checkPart squareFive 252 rowsSquareFive 448 16 = true := by decide +kernel
private theorem part464 : checkPart squareFive 252 rowsSquareFive 464 16 = true := by decide +kernel
private theorem part480 : checkPart squareFive 252 rowsSquareFive 480 16 = true := by decide +kernel
private theorem part496 : checkPart squareFive 252 rowsSquareFive 496 16 = true := by decide +kernel

theorem testedSquareFive : testRows squareFive 252 rowsSquareFive = true := by
  rw [testRows,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change ((List.range (2*252)).drop 0).all (compares squareFive 252 rowsSquareFive) = true
  refine addPart _ _ _ 0 16 part0 ?_
  refine addPart _ _ _ 16 16 part16 ?_
  refine addPart _ _ _ 32 16 part32 ?_
  refine addPart _ _ _ 48 16 part48 ?_
  refine addPart _ _ _ 64 16 part64 ?_
  refine addPart _ _ _ 80 16 part80 ?_
  refine addPart _ _ _ 96 16 part96 ?_
  refine addPart _ _ _ 112 16 part112 ?_
  refine addPart _ _ _ 128 16 part128 ?_
  refine addPart _ _ _ 144 16 part144 ?_
  refine addPart _ _ _ 160 16 part160 ?_
  refine addPart _ _ _ 176 16 part176 ?_
  refine addPart _ _ _ 192 16 part192 ?_
  refine addPart _ _ _ 208 16 part208 ?_
  refine addPart _ _ _ 224 16 part224 ?_
  refine addPart _ _ _ 240 16 part240 ?_
  refine addPart _ _ _ 256 16 part256 ?_
  refine addPart _ _ _ 272 16 part272 ?_
  refine addPart _ _ _ 288 16 part288 ?_
  refine addPart _ _ _ 304 16 part304 ?_
  refine addPart _ _ _ 320 16 part320 ?_
  refine addPart _ _ _ 336 16 part336 ?_
  refine addPart _ _ _ 352 16 part352 ?_
  refine addPart _ _ _ 368 16 part368 ?_
  refine addPart _ _ _ 384 16 part384 ?_
  refine addPart _ _ _ 400 16 part400 ?_
  refine addPart _ _ _ 416 16 part416 ?_
  refine addPart _ _ _ 432 16 part432 ?_
  refine addPart _ _ _ 448 16 part448 ?_
  refine addPart _ _ _ 464 16 part464 ?_
  refine addPart _ _ _ 480 16 part480 ?_
  refine addPart _ _ _ 496 16 part496 ?_
  rw [List.drop_eq_nil_of_le (by rw [List.length_range]; decide)]
  rfl

end ACSP.Hurwitz.Machine
