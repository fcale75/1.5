import ACSP.HurwitzDescendedColumns

/-! # Multiplication on a single block at either prime -/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

def readDigit (r x : ℕ) : k :=
  ∑ i ∈ Finset.range r, if x.testBit i then a^i else 0

def digitAt (r x j : ℕ) := (x >>> (j*r)) &&& (2^r-1)

theorem digit_lt (r x j : ℕ) : digitAt r x j < 2^r := by
  rw [digitAt,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem digit_bit (r x j i : ℕ) (hi : i < r) :
    (digitAt r x j).testBit i = x.testBit (j*r+i) := by
  rw [digitAt,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.and_true,Nat.testBit_shiftRight]

theorem digit_two (poly : a^2 = 1+a) {x : ℕ} (hx : x < 4) :
    Formula.times 3 x < 4 ∧ readDigit a 2 (Formula.times 3 x) = a * readDigit a 2 x := by
  have bits : ∀ i : Fin 4, Formula.times 3 i.val < 4 ∧
      (Formula.times 3 i.val).testBit 0 = i.val.testBit 1 ∧
      (Formula.times 3 i.val).testBit 1 = (i.val.testBit 0 ^^ i.val.testBit 1) := by
    decide +kernel
  obtain ⟨h,h₀,h₁⟩ := bits ⟨x,hx⟩
  refine ⟨h,?_⟩
  simp only [readDigit,Finset.sum_range_succ,Finset.sum_range_zero,h₀,h₁]
  cases x.testBit 0 <;> cases x.testBit 1 <;>
    simp [mul_add,← pow_two,poly,← add_assoc,CharTwo.add_self_eq_zero,add_comm]

theorem digit_iterate {p : ℕ} (hp : p = 3 ∨ p = 5) (poly : a^(Formula.degree p) = 1+a)
    {x : ℕ} (hx : x < 2^Formula.degree p) (i : ℕ) :
    ((Formula.times p)^[i]) x < 2^Formula.degree p ∧
    readDigit a (Formula.degree p) (((Formula.times p)^[i]) x) =
      a^i * readDigit a (Formula.degree p) x := by
  rcases hp with rfl|rfl
  · induction i with
    | zero => simp [hx]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have step := digit_two a poly ih.1
      exact ⟨step.1,by rw [show Formula.degree 3 = 2 by rfl,step.2,
        show 2 = Formula.degree 3 by rfl,ih.2,pow_succ',mul_assoc]⟩
  exact read_iterate a poly hx i

end
end ACSP.Hurwitz.FiniteModel
