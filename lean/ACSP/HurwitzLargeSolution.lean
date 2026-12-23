import ACSP.HurwitzGeometricRanks

/-!
# A lift of the solution at 5 to the 64-dimensional module

Keep the same 252 bits for the even functions. The last four bits
are the extra line. The lift assigns zero to A and the very same
vector as before to B, with zero in the extra coordinate.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

def highA : ℕ := 0x37b0d117b0d17b0d7b0d10d17b0fd31310fd310fd0fd3110fd355555111113372dee3665ee365ee35ee366365ee1f6e6e61f6e61f61f6e661f6f7777666666efca6a9d986a9d86a9c6a9d89d86a87cb8b887cb887c87cb9887cbddddd99998aaecec3544ec354ec35ec354354ec3e5c4c43e5c43e53e5c443e5c5555544444ccd
def highAInv : ℕ := 0x71f2e221f2e21f2e1f2e22e21f29e727229e7229e29e72229e766666222227743c7e98887e9887e987e98a9887e85bcbca85bca85a85bc8a85bd999988888bfd0f0fb7330fb730fb70fb73b730fb16f2f3b16f3b17b16f33b16f7777733332ee4d7db9887db987db97db98b987db79d8d8b79d8b79b79d88b79d9999988888dd1
def highB : ℕ := 0x30000080001000010000080005000050000780007800050000100000800078002c0002000024000240002000034000340001c0001c0003400024000200001c000a000080001800018000080001c0001c00006000060001c000180000800006000c0000300004000040000300005000050000e0000e0000500004000030000e000
def highBInv : ℕ := 0x700000000000000000000000000000000000000000000000000672f67721a2983c00000000000000000000000000000000000000000000000001bebdbfc84a840e000000000000000000000000000000000000000000000000016faf6ef313b00d000000000000000000000000000000000000000000000000009dbd9dd878b70

def extendMatrix (m h : ℕ) : ℕ := m + (h <<< (257 * 252))

def large : Data where
  logWidth := 8
  shift := five.shift
  a := extendMatrix five.a highA
  ai := extendMatrix five.ai highAInv
  b := extendMatrix five.b highB
  bi := extendMatrix five.bi highBInv

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem large_checks : checks large 256 = true := by decide +kernel

private theorem liftBlock0 : block large 0 5 = true := by decide +kernel
private theorem liftBlock5 : block large 5 5 = true := by decide +kernel
private theorem liftBlock10 : block large 10 5 = true := by decide +kernel
private theorem liftBlock15 : block large 15 5 = true := by decide +kernel
private theorem liftBlock20 : block large 20 5 = true := by decide +kernel
private theorem liftBlock25 : block large 25 5 = true := by decide +kernel
private theorem liftBlock30 : block large 30 5 = true := by decide +kernel
private theorem liftBlock35 : block large 35 5 = true := by decide +kernel
private theorem liftBlock40 : block large 40 5 = true := by decide +kernel
private theorem liftBlock45 : block large 45 5 = true := by decide +kernel
private theorem liftBlock50 : block large 50 5 = true := by decide +kernel
private theorem liftBlock55 : block large 55 5 = true := by decide +kernel
private theorem liftBlock60 : block large 60 5 = true := by decide +kernel
private theorem liftBlock65 : block large 65 5 = true := by decide +kernel

theorem large_valid : large.valid = true := by
  change ((relations large.left large.right).drop 0).all (fun q => q.f 0 == 0) = true
  refine blocks large 0 5 liftBlock0 ?_
  refine blocks large 5 5 liftBlock5 ?_
  refine blocks large 10 5 liftBlock10 ?_
  refine blocks large 15 5 liftBlock15 ?_
  refine blocks large 20 5 liftBlock20 ?_
  refine blocks large 25 5 liftBlock25 ?_
  refine blocks large 30 5 liftBlock30 ?_
  refine blocks large 35 5 liftBlock35 ?_
  refine blocks large 40 5 liftBlock40 ?_
  refine blocks large 45 5 liftBlock45 ?_
  refine blocks large 50 5 liftBlock50 ?_
  refine blocks large 55 5 liftBlock55 ?_
  refine blocks large 60 5 liftBlock60 ?_
  refine blocks large 65 5 liftBlock65 ?_
  rw [List.drop_eq_nil_of_le (by decide +kernel)]
  rfl

end ACSP.Hurwitz.Machine
