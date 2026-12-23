import ACSP.ZetaFirstTerm
import Mathlib.Algebra.Polynomial.Reverse

/-! # Euler polynomials indexed by the integer valuations -/
namespace ACSP.ClassSet.Kirillov
open Polynomial
noncomputable section

def coeffAt (A : Polynomial ℂ) (i : ℤ) := if i < 0 then 0 else A.coeff i.toNat

theorem coeffAt_one (i : ℤ) : coeffAt 1 i = if i = 0 then 1 else 0 := by
  unfold coeffAt
  rw [coeff_one]
  split_ifs <;> first | rfl | omega

theorem coeffAt_add (A B : Polynomial ℂ) (i : ℤ) :
    coeffAt (A+B) i = coeffAt A i + coeffAt B i := by
  simp only [coeffAt,coeff_add]
  split <;> simp

theorem coeffAt_mul (A : Polynomial ℂ) (n : ℕ) (a : ℂ) (i : ℤ) :
    coeffAt (monomial n a * A) i = a * coeffAt A (i-n) := by
  unfold coeffAt
  rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split_ifs <;> try omega
  all_goals simp [show (i-(n:ℤ)).toNat = i.toNat-n by omega]

theorem coeffAt_reverse (B : Polynomial ℂ) (i : ℤ) :
    coeffAt B.reverse i = coeffAt B (B.natDegree-i) := by
  unfold coeffAt
  rw [coeff_reverse]
  split_ifs
  · omega
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [revAt_le (by omega),show B.natDegree-i.toNat = ((B.natDegree:ℤ)-i).toNat by omega]

theorem normalized_delta {A : Polynomial ℂ} (unit : A.coeff 0 = 1)
    {f : ℤ → ℂ} (test : ∀ i, f i = if i = 0 then 1 else 0) (i : ℤ) :
    normalized A f i = coeffAt A i := by
  unfold normalized coeffAt
  by_cases pos : 0 < i ∧ i ≤ A.natDegree
  · have le : i.toNat-1 < A.natDegree := by omega
    rw [Finset.sum_eq_single_of_mem (i.toNat-1) (Finset.mem_range.mpr le)]
    · rw [test,test,show i.toNat-1+1 = i.toNat by omega]
      simp [show ¬ i < 0 by omega,show i ≠ 0 by omega,
        show i-((i.toNat-1:ℕ):ℤ)-1 = 0 by omega]
    intro j _ hj
    simp [test,show i-(j:ℤ)-1 ≠ 0 by omega]
  rw [Finset.sum_eq_zero,add_zero,test]
  · rcases lt_trichotomy i 0 with lt|rfl|gt
    · simp [lt,lt.ne]
    · simp [unit]
    simp [gt.ne',gt.not_gt,coeff_eq_zero_of_natDegree_lt (show A.natDegree < i.toNat by omega)]
  intro j hj
  have := Finset.mem_range.mp hj
  simp [test,show i-(j:ℤ)-1 ≠ 0 by omega]

end
end ACSP.ClassSet.Kirillov
