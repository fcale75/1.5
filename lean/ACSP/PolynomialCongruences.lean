import ACSP.CommonIntegralLevel
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Clearing denominators in a change of coordinates

For any finite collection of rational polynomials one denominator d
works for every modulus n. Integer inputs congruent modulo dn give
outputs differing by n times an integer. -/
namespace ACSP.Arithmetic.Principal
open MvPolynomial
noncomputable section
variable {I J : Type}

def rationalValues (x : I → ℤ) : I → ℚ := fun a => (x a : ℚ)

theorem clear_polynomial (P : MvPolynomial I ℚ) :
    ∃ (d : ℕ+) (Q : MvPolynomial I ℤ), ∀ x : I → ℤ,
      (d.val : ℚ) * eval (rationalValues x) P = (eval x Q : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨⟨a.den,a.den_pos⟩,C a.num,?_⟩
    intro x
    rw [eval_C,eval_C]
    exact Rat.den_mul_eq_num a
  | add P Q hp hq =>
    obtain ⟨d,U,hu⟩ := hp
    obtain ⟨e,V,hv⟩ := hq
    refine ⟨d*e,C (e.val : ℤ) * U + C (d.val : ℤ) * V,?_⟩
    intro x
    simp only [map_add,map_mul,eval_C,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      PNat.mul_coe,Nat.cast_mul,← hu,← hv]
    ring
  | mul_X P i hp =>
    obtain ⟨d,U,hu⟩ := hp
    refine ⟨d,U * X i,?_⟩
    intro x
    rw [map_mul,← mul_assoc,hu,eval_X,map_mul,eval_X,Int.cast_mul]
    rfl

theorem integral_eval_dvd (Q : MvPolynomial I ℤ) (x y : I → ℤ) (n : ℤ)
    (h : ∀ i, n ∣ x i - y i) : n ∣ eval x Q - eval y Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P i hp =>
    rw [map_mul,map_mul,eval_X,eval_X,
      show eval x P * x i - eval y P * y i =
        (eval x P - eval y P) * x i + eval y P * (x i - y i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

theorem polynomial_difference (P : MvPolynomial I ℚ) :
    ∃ d : ℕ+, ∀ (n : ℕ+) (x y : I → ℤ), (∀ i, ((d*n).val : ℤ) ∣ x i - y i) →
      ∃ z : ℤ, eval (rationalValues x) P - eval (rationalValues y) P = (n.val : ℚ) * z := by
  obtain ⟨d,Q,hQ⟩ := clear_polynomial P
  refine ⟨d,?_⟩
  intro n x y h
  obtain ⟨z,hz⟩ := integral_eval_dvd Q x y _ h
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr d.ne_zero : (d.val : ℚ) ≠ 0)
  rw [mul_sub,hQ,hQ,← Int.cast_sub,hz,Int.cast_mul,Int.cast_natCast,
    PNat.mul_coe,Nat.cast_mul,mul_assoc]

theorem common_denominator [Fintype J] (P : J → MvPolynomial I ℚ) :
    ∃ d : ℕ+, ∀ (n : ℕ+) (x y : I → ℤ), (∀ i, ((d*n).val : ℤ) ∣ x i - y i) →
      ∀ j, ∃ z : ℤ, eval (rationalValues x) (P j) - eval (rationalValues y) (P j) =
        (n.val : ℚ) * z := by
  classical
  choose d hd using fun j => polynomial_difference (P j)
  refine ⟨∏ j, d j,?_⟩
  intro n x y h j
  apply hd j n x y
  intro i
  refine dvd_trans ?_ (h i)
  have dv := mul_dvd_mul (Finset.dvd_prod_of_mem d (Finset.mem_univ j)) (dvd_refl n)
  exact_mod_cast PNat.dvd_iff.mp dv

end
end ACSP.Arithmetic.Principal
