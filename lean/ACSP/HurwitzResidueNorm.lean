import ACSP.HurwitzCanonicalLevels

/-! # Reduction of the reduced norm at two -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

include root

theorem residue_cube (x : Tuple) :
    residueValue z x ^ 3 = (x.norm : K) := by
  obtain ⟨a,b,c,d⟩ := x
  have zz : z^2 = z+1 := CharTwo.add_eq_zero.mp (by rw [← add_assoc,root])
  rw [pow_succ, ← frobenius_def]
  simp only [residueValue,Tuple.norm,map_add,map_mul,map_intCast,frobenius_def,zz,
    Int.cast_mul,Int.cast_add]
  linear_combination (d:K)^2 * root +
    ((a:K)*b+a*c+b*c+(a+b+c)*d*z-d^2) * (CharTwo.two_eq_zero (R := K))

theorem kernel_even (q : order) :
    residueOrder z root q = 0 ↔ Even (digits q.val).norm := by
  change residueValue z (digits q.val) = 0 ↔ _
  rw [even_iff_two_dvd,← show ((2:ℕ):ℤ) = 2 from rfl,← CharP.intCast_eq_zero_iff K 2,
    ← residue_cube z root]
  simp

end
end ACSP.Hurwitz.Arithmetic
