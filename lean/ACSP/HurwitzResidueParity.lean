import ACSP.HurwitzResidueNorm

/-! # The two parity conditions defining the prime above two -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

include root

theorem residue_parity (a b c d : ℤ) :
    residueValue z (a,b,c,d) = 0 ↔ 2 ∣ a+b+c ∧ 2 ∣ d := by
  have char (n : ℤ) : (n:K) = 0 ↔ 2 ∣ n := CharP.intCast_eq_zero_iff K 2 n
  have zz : z^2 = z+1 := CharTwo.add_eq_zero.mp (by rw [← add_assoc,root])
  rw [← char,← char]
  simp only [residueValue,Int.cast_add]
  constructor
  · intro h
    have sq := congrArg (frobenius K 2) h
    simp only [map_add,map_mul,map_intCast,map_zero,frobenius_def,zz] at sq
    have hd : (d:K) = 0 := by linear_combination sq - h
    rw [hd,zero_mul,add_zero] at h
    exact ⟨h,hd⟩
  rintro ⟨h,e⟩
  rw [h,e,zero_mul,zero_add]

end
end ACSP.Hurwitz.Arithmetic
