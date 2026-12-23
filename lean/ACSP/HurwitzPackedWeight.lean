import ACSP.HurwitzPackedDigit

/-! # Reading the coefficient attached to one momentum

The two binary encodings use exponents modulo three and fifteen.
In either case the weight is the cubic character times the input
coefficient times the relevant power of the additive character.
-/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)
variable {p : ℕ} (hp : p = 3 ∨ p = 5) (poly : a^Formula.degree p = 1+a)

include hp poly in
theorem root_digit (n : ℕ) :
    Formula.root p n < 2^Formula.degree p ∧
    readDigit a (Formula.degree p) (Formula.root p n) = a^n := by
  have e : Formula.root p n = ((Formula.times p)^[n]) 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Formula.root,ih,Function.iterate_succ_apply']
  have h : 1 < 2^Formula.degree p := by unfold Formula.degree; split <;> decide
  have one : readDigit a (Formula.degree p) 1 = 1 := by
    have pos : 0 < Formula.degree p := by unfold Formula.degree; split <;> decide
    have bit (i : ℕ) : (1:ℕ).testBit i = decide (0 = i) := by
      exact Nat.testBit_two_pow (n := 0)
    simp [readDigit,bit,pos]
  rw [e]
  have step := digit_iterate a hp poly h n
  rw [one,mul_one] at step
  exact step

omit [CharP k 2] in
theorem power_mod_period {m : ℕ} (h : a^m = 1) (n : ℕ) : a^(n%m) = a^n := by
  have eq := congrArg (fun l => a^l) (Nat.mod_add_div n m)
  rw [pow_add,pow_mul,h,one_pow,mul_one] at eq
  exact eq

include hp poly in
theorem weight_digit (j r : ℕ) :
    Formula.weight p j r < 2^Formula.degree p ∧
    readDigit a (Formula.degree p) (Formula.weight p j r) =
      (a^(if p = 3 then 1 else 5) * a^j) * (a^(if p = 3 then 1 else 3))^r := by
  have h := root_digit a hp poly
  rcases hp with rfl|rfl
  · have period := (h 3).2.symm.trans (h 0).2
    rw [pow_zero] at period
    simp only [Formula.weight,↓reduceIte]
    refine ⟨(h _).1,?_⟩
    rw [(h _).2,power_mod_period a period,pow_add,pow_add,pow_one]
    ring
  have period : a^15 = 1 := ((h 15).2.symm.trans (h 0).2).trans (pow_zero a)
  simp only [Formula.weight,show ¬ (5:ℕ) = 3 by decide,↓reduceIte]
  refine ⟨(h _).1,?_⟩
  rw [(h _).2,power_mod_period a period,pow_add,pow_add,pow_mul]
  ring

end
end ACSP.Hurwitz.FiniteModel
