import ACSP.DoublingMatrix

/-! # The square formula for a Hermitian matrix in the doubled algebra -/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : F}

variable [CharZero F]
local notation "H" => gram (D := D) d

set_option maxHeartbeats 1000000 in
theorem correction_eq (u : Col D) :
    correction (skew d u) = d • (rankOne H u - tr B (rankOne H u) • (1 : Mat D)) := by
  have fix (i : Fin 3) : star (rankOne H u i i) = rankOne H u i i := by
    rw [rankOne,mul_gram,star_scale B,vecMulVec_apply,Pi.star_apply,star_mul,star_star]
  ext i j
  rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,trace_scalar B fix]
  fin_cases i <;> fin_cases j <;>
    simp [correction,skew,Fin.sum_univ_three,star_scale B,rankOne,mul_gram,vecMulVec_apply,smul_add,smul_sub] <;> abel

set_option maxHeartbeats 1800000 in
theorem mixed_eq (nd : d ≠ 0) {A : Mat D} (h : Aᴴ * H = H * A) (u : Col D) :
    mixed A (skew d u) = skew d (tr B A • u - A *ᵥ u) := by
  have fix := diagonal_fixed nd h
  have a : A 0 1 = star (A 1 0) := by
    have e := congrFun (congrFun h 0) 1
    simpa [gram_mul,mul_gram] using e.symm
  have b : A 0 2 = d • star (A 2 0) := by
    have e := congrFun (congrFun h 0) 2
    simpa [gram_mul,mul_gram] using e.symm
  have c : A 1 2 = d • star (A 2 1) := by
    have e := congrFun (congrFun h 1) 2
    simpa [gram_mul,mul_gram] using e.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixed,skew,Fin.sum_univ_three,mulVec,dotProduct,trace_scalar B fix,
      a,b,c,star_scale B,fix,add_mul,smul_add,smul_sub] <;> abel

end
end ACSP.Cayley.Double
