import ACSP.HurwitzFullAction

/-!
# Explicit solutions with prescribed value at zero

In addition to the solution with value 1 at B, take its multiples
by the other basis elements of the coefficient field. Verify each
translation directly on all seventy relators.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false

def threeShift1 : Data := { three with shift := 0x8b3f10e }

theorem threeShift1_valid : threeShift1.valid = true := by decide +kernel

def fiveShift1 : Data := { five with shift := 0x189a473e51fc33162f6a93d9b3221fa37fcdb8ce480a567e007000000000002 }

private theorem shift1block0 : block fiveShift1 0 5 = true := by decide +kernel
private theorem shift1block5 : block fiveShift1 5 5 = true := by decide +kernel
private theorem shift1block10 : block fiveShift1 10 5 = true := by decide +kernel
private theorem shift1block15 : block fiveShift1 15 5 = true := by decide +kernel
private theorem shift1block20 : block fiveShift1 20 5 = true := by decide +kernel
private theorem shift1block25 : block fiveShift1 25 5 = true := by decide +kernel
private theorem shift1block30 : block fiveShift1 30 5 = true := by decide +kernel
private theorem shift1block35 : block fiveShift1 35 5 = true := by decide +kernel
private theorem shift1block40 : block fiveShift1 40 5 = true := by decide +kernel
private theorem shift1block45 : block fiveShift1 45 5 = true := by decide +kernel
private theorem shift1block50 : block fiveShift1 50 5 = true := by decide +kernel
private theorem shift1block55 : block fiveShift1 55 5 = true := by decide +kernel
private theorem shift1block60 : block fiveShift1 60 5 = true := by decide +kernel
private theorem shift1block65 : block fiveShift1 65 5 = true := by decide +kernel

theorem fiveShift1_valid : fiveShift1.valid = true := by
  change ((relations fiveShift1.left fiveShift1.right).drop 0).all (fun q => q.f 0 == 0) = true
  refine blocks fiveShift1 0 5 shift1block0 ?_
  refine blocks fiveShift1 5 5 shift1block5 ?_
  refine blocks fiveShift1 10 5 shift1block10 ?_
  refine blocks fiveShift1 15 5 shift1block15 ?_
  refine blocks fiveShift1 20 5 shift1block20 ?_
  refine blocks fiveShift1 25 5 shift1block25 ?_
  refine blocks fiveShift1 30 5 shift1block30 ?_
  refine blocks fiveShift1 35 5 shift1block35 ?_
  refine blocks fiveShift1 40 5 shift1block40 ?_
  refine blocks fiveShift1 45 5 shift1block45 ?_
  refine blocks fiveShift1 50 5 shift1block50 ?_
  refine blocks fiveShift1 55 5 shift1block55 ?_
  refine blocks fiveShift1 60 5 shift1block60 ?_
  refine blocks fiveShift1 65 5 shift1block65 ?_
  rw [List.drop_eq_nil_of_le (by decide +kernel)]
  rfl

def fiveShift2 : Data := { five with shift := 0x23178e6fa2db662c4dc7169156442d76edb953bf8307acef00e000000000004 }

private theorem shift2block0 : block fiveShift2 0 5 = true := by decide +kernel
private theorem shift2block5 : block fiveShift2 5 5 = true := by decide +kernel
private theorem shift2block10 : block fiveShift2 10 5 = true := by decide +kernel
private theorem shift2block15 : block fiveShift2 15 5 = true := by decide +kernel
private theorem shift2block20 : block fiveShift2 20 5 = true := by decide +kernel
private theorem shift2block25 : block fiveShift2 25 5 = true := by decide +kernel
private theorem shift2block30 : block fiveShift2 30 5 = true := by decide +kernel
private theorem shift2block35 : block fiveShift2 35 5 = true := by decide +kernel
private theorem shift2block40 : block fiveShift2 40 5 = true := by decide +kernel
private theorem shift2block45 : block fiveShift2 45 5 = true := by decide +kernel
private theorem shift2block50 : block fiveShift2 50 5 = true := by decide +kernel
private theorem shift2block55 : block fiveShift2 55 5 = true := by decide +kernel
private theorem shift2block60 : block fiveShift2 60 5 = true := by decide +kernel
private theorem shift2block65 : block fiveShift2 65 5 = true := by decide +kernel

theorem fiveShift2_valid : fiveShift2.valid = true := by
  change ((relations fiveShift2.left fiveShift2.right).drop 0).all (fun q => q.f 0 == 0) = true
  refine blocks fiveShift2 0 5 shift2block0 ?_
  refine blocks fiveShift2 5 5 shift2block5 ?_
  refine blocks fiveShift2 10 5 shift2block10 ?_
  refine blocks fiveShift2 15 5 shift2block15 ?_
  refine blocks fiveShift2 20 5 shift2block20 ?_
  refine blocks fiveShift2 25 5 shift2block25 ?_
  refine blocks fiveShift2 30 5 shift2block30 ?_
  refine blocks fiveShift2 35 5 shift2block35 ?_
  refine blocks fiveShift2 40 5 shift2block40 ?_
  refine blocks fiveShift2 45 5 shift2block45 ?_
  refine blocks fiveShift2 50 5 shift2block50 ?_
  refine blocks fiveShift2 55 5 shift2block55 ?_
  refine blocks fiveShift2 60 5 shift2block60 ?_
  refine blocks fiveShift2 65 5 shift2block65 ?_
  rw [List.drop_eq_nil_of_le (by decide +kernel)]
  rfl

def fiveShift3 : Data := { five with shift := 0x462e3fcd7495cc4b89be2c12ac8849ecf951a65d360e7bfd00f000000000008 }

private theorem shift3block0 : block fiveShift3 0 5 = true := by decide +kernel
private theorem shift3block5 : block fiveShift3 5 5 = true := by decide +kernel
private theorem shift3block10 : block fiveShift3 10 5 = true := by decide +kernel
private theorem shift3block15 : block fiveShift3 15 5 = true := by decide +kernel
private theorem shift3block20 : block fiveShift3 20 5 = true := by decide +kernel
private theorem shift3block25 : block fiveShift3 25 5 = true := by decide +kernel
private theorem shift3block30 : block fiveShift3 30 5 = true := by decide +kernel
private theorem shift3block35 : block fiveShift3 35 5 = true := by decide +kernel
private theorem shift3block40 : block fiveShift3 40 5 = true := by decide +kernel
private theorem shift3block45 : block fiveShift3 45 5 = true := by decide +kernel
private theorem shift3block50 : block fiveShift3 50 5 = true := by decide +kernel
private theorem shift3block55 : block fiveShift3 55 5 = true := by decide +kernel
private theorem shift3block60 : block fiveShift3 60 5 = true := by decide +kernel
private theorem shift3block65 : block fiveShift3 65 5 = true := by decide +kernel

theorem fiveShift3_valid : fiveShift3.valid = true := by
  change ((relations fiveShift3.left fiveShift3.right).drop 0).all (fun q => q.f 0 == 0) = true
  refine blocks fiveShift3 0 5 shift3block0 ?_
  refine blocks fiveShift3 5 5 shift3block5 ?_
  refine blocks fiveShift3 10 5 shift3block10 ?_
  refine blocks fiveShift3 15 5 shift3block15 ?_
  refine blocks fiveShift3 20 5 shift3block20 ?_
  refine blocks fiveShift3 25 5 shift3block25 ?_
  refine blocks fiveShift3 30 5 shift3block30 ?_
  refine blocks fiveShift3 35 5 shift3block35 ?_
  refine blocks fiveShift3 40 5 shift3block40 ?_
  refine blocks fiveShift3 45 5 shift3block45 ?_
  refine blocks fiveShift3 50 5 shift3block50 ?_
  refine blocks fiveShift3 55 5 shift3block55 ?_
  refine blocks fiveShift3 60 5 shift3block60 ?_
  refine blocks fiveShift3 65 5 shift3block65 ?_
  rw [List.drop_eq_nil_of_le (by decide +kernel)]
  rfl

theorem translations (p : ℕ) (hp : p = 3 ∨ p = 5) (i : ℕ) (hi : i < Formula.degree p) :
    ∃ x : ℕ, { data p with shift := x }.valid = true ∧
      x &&& (2^Formula.degree p - 1) = 2^i := by
  rcases hp with rfl|rfl
  · change i < 2 at hi
    interval_cases i
    · exact ⟨three.shift,three_valid,by decide +kernel⟩
    exact ⟨threeShift1.shift,threeShift1_valid,by decide +kernel⟩
  change i < 4 at hi
  interval_cases i
  · exact ⟨five.shift,five_valid,by decide +kernel⟩
  · exact ⟨fiveShift1.shift,fiveShift1_valid,by decide +kernel⟩
  · exact ⟨fiveShift2.shift,fiveShift2_valid,by decide +kernel⟩
  exact ⟨fiveShift3.shift,fiveShift3_valid,by decide +kernel⟩

end ACSP.Hurwitz.Machine
