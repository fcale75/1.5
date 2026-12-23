import ACSP.HurwitzRowCheck

/-! # Verification of the 248 selected binary rows at five -/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem columns0 : checkPart (simpleData 5) 248 rowsFive 0 16 = true := by decide +kernel
theorem columns16 : checkPart (simpleData 5) 248 rowsFive 16 16 = true := by decide +kernel
theorem columns32 : checkPart (simpleData 5) 248 rowsFive 32 16 = true := by decide +kernel
theorem columns48 : checkPart (simpleData 5) 248 rowsFive 48 16 = true := by decide +kernel
theorem columns64 : checkPart (simpleData 5) 248 rowsFive 64 16 = true := by decide +kernel
theorem columns80 : checkPart (simpleData 5) 248 rowsFive 80 16 = true := by decide +kernel
theorem columns96 : checkPart (simpleData 5) 248 rowsFive 96 16 = true := by decide +kernel
theorem columns112 : checkPart (simpleData 5) 248 rowsFive 112 16 = true := by decide +kernel
theorem columns128 : checkPart (simpleData 5) 248 rowsFive 128 16 = true := by decide +kernel
theorem columns144 : checkPart (simpleData 5) 248 rowsFive 144 16 = true := by decide +kernel
theorem columns160 : checkPart (simpleData 5) 248 rowsFive 160 16 = true := by decide +kernel
theorem columns176 : checkPart (simpleData 5) 248 rowsFive 176 16 = true := by decide +kernel
theorem columns192 : checkPart (simpleData 5) 248 rowsFive 192 16 = true := by decide +kernel
theorem columns208 : checkPart (simpleData 5) 248 rowsFive 208 16 = true := by decide +kernel
theorem columns224 : checkPart (simpleData 5) 248 rowsFive 224 16 = true := by decide +kernel
theorem columns240 : checkPart (simpleData 5) 248 rowsFive 240 16 = true := by decide +kernel
theorem columns256 : checkPart (simpleData 5) 248 rowsFive 256 16 = true := by decide +kernel
theorem columns272 : checkPart (simpleData 5) 248 rowsFive 272 16 = true := by decide +kernel
theorem columns288 : checkPart (simpleData 5) 248 rowsFive 288 16 = true := by decide +kernel
theorem columns304 : checkPart (simpleData 5) 248 rowsFive 304 16 = true := by decide +kernel
theorem columns320 : checkPart (simpleData 5) 248 rowsFive 320 16 = true := by decide +kernel
theorem columns336 : checkPart (simpleData 5) 248 rowsFive 336 16 = true := by decide +kernel
theorem columns352 : checkPart (simpleData 5) 248 rowsFive 352 16 = true := by decide +kernel
theorem columns368 : checkPart (simpleData 5) 248 rowsFive 368 16 = true := by decide +kernel
theorem columns384 : checkPart (simpleData 5) 248 rowsFive 384 16 = true := by decide +kernel
theorem columns400 : checkPart (simpleData 5) 248 rowsFive 400 16 = true := by decide +kernel
theorem columns416 : checkPart (simpleData 5) 248 rowsFive 416 16 = true := by decide +kernel
theorem columns432 : checkPart (simpleData 5) 248 rowsFive 432 16 = true := by decide +kernel
theorem columns448 : checkPart (simpleData 5) 248 rowsFive 448 16 = true := by decide +kernel
theorem columns464 : checkPart (simpleData 5) 248 rowsFive 464 16 = true := by decide +kernel
theorem columns480 : checkPart (simpleData 5) 248 rowsFive 480 16 = true := by decide +kernel

theorem rows_five : testRows (simpleData 5) 248 rowsFive = true := by
  rw [testRows,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change ((List.range (2*248)).drop 0).all (compares (simpleData 5) 248 rowsFive) = true
  refine addPart _ _ _ 0 16 columns0 ?_
  refine addPart _ _ _ 16 16 columns16 ?_
  refine addPart _ _ _ 32 16 columns32 ?_
  refine addPart _ _ _ 48 16 columns48 ?_
  refine addPart _ _ _ 64 16 columns64 ?_
  refine addPart _ _ _ 80 16 columns80 ?_
  refine addPart _ _ _ 96 16 columns96 ?_
  refine addPart _ _ _ 112 16 columns112 ?_
  refine addPart _ _ _ 128 16 columns128 ?_
  refine addPart _ _ _ 144 16 columns144 ?_
  refine addPart _ _ _ 160 16 columns160 ?_
  refine addPart _ _ _ 176 16 columns176 ?_
  refine addPart _ _ _ 192 16 columns192 ?_
  refine addPart _ _ _ 208 16 columns208 ?_
  refine addPart _ _ _ 224 16 columns224 ?_
  refine addPart _ _ _ 240 16 columns240 ?_
  refine addPart _ _ _ 256 16 columns256 ?_
  refine addPart _ _ _ 272 16 columns272 ?_
  refine addPart _ _ _ 288 16 columns288 ?_
  refine addPart _ _ _ 304 16 columns304 ?_
  refine addPart _ _ _ 320 16 columns320 ?_
  refine addPart _ _ _ 336 16 columns336 ?_
  refine addPart _ _ _ 352 16 columns352 ?_
  refine addPart _ _ _ 368 16 columns368 ?_
  refine addPart _ _ _ 384 16 columns384 ?_
  refine addPart _ _ _ 400 16 columns400 ?_
  refine addPart _ _ _ 416 16 columns416 ?_
  refine addPart _ _ _ 432 16 columns432 ?_
  refine addPart _ _ _ 448 16 columns448 ?_
  refine addPart _ _ _ 464 16 columns464 ?_
  refine addPart _ _ _ 480 16 columns480 ?_
  rw [List.drop_eq_nil_of_le (by rw [List.length_range])]
  rfl

end ACSP.Hurwitz.Machine
