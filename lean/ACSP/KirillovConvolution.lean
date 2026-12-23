import ACSP.KirillovOldforms

/-! # Multiplication of a Laurent expansion by a polynomial -/
namespace ACSP.ClassSet.Kirillov
open Polynomial
noncomputable section

def convolve (A : Polynomial ℂ) (f : ℤ → ℂ) (i : ℤ) :=
  A.sum fun n a => a * f (i-n)

theorem convolve_step (A : Polynomial ℂ) (c : ℂ) (n : ℕ) (f : ℤ → ℂ) (i : ℤ) :
    convolve (A + monomial n c) f i = convolve A f i + c * f (i-n) := by
  unfold convolve
  rw [sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    sum_monomial_index (n := n) c (fun j a => a * f (i-j)) (zero_mul _)]

theorem convolve_coeff (A : Polynomial ℂ) (f : ℤ → ℂ) (i : ℤ) :
    convolve A f i = A.coeff 0 * f i +
      ∑ j ∈ Finset.range A.natDegree, A.coeff (j+1) * f (i-j-1) := by
  rw [convolve,sum_over_range A (f := fun j a => a * f (i-j)) (fun _ => zero_mul _),Finset.sum_range_succ',add_comm]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,sub_add_eq_sub_sub]

theorem convolve_first (A : Polynomial ℂ) {f : ℤ → ℂ} {i : ℤ} (h : vanishesBelow f i) :
    convolve A f i = A.coeff 0 * f i := by
  rw [convolve_coeff,Finset.sum_eq_zero,add_zero]
  intro j _
  rw [h _ (by omega),mul_zero]

theorem convolve_normal {A : Polynomial ℂ} (a : A.coeff 0 = 1) (f : ℤ → ℂ) (i : ℤ) :
    convolve A f i = normalized A f i := by
  rw [convolve_coeff,a,one_mul,normalized]

theorem convolve_linear (A : Polynomial ℂ) (f g : ℤ → ℂ) (c : ℂ) (s i : ℤ) :
    convolve A (fun j => f j + c * g (j+s)) i =
      convolve A f i + c * convolve A g (i+s) := by
  simp only [convolve,sum_def,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show i-(j:ℤ)+s = i+s-j by omega,mul_left_comm]

end
end ACSP.ClassSet.Kirillov
