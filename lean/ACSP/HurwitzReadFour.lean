import ACSP.HurwitzLevelsFromTables

/-!
# Four binary coefficients in the basis 1, a, a², a³

Multiplication by the polynomial generator shifts the coefficients.
The high bit returns as 1+a by the defining relation.
-/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

def readFour (n : ℕ) : k :=
  ∑ i ∈ Finset.range 4, if n.testBit i then a^i else 0

omit [CharP k 2] in
theorem read_power (i : ℕ) (hi : i < 4) : readFour a (2^i) = a^i := by
  simp [readFour,Nat.testBit_two_pow,hi]

theorem read_xor (x y : ℕ) :
    readFour a (x ^^^ y) = readFour a x + readFour a y := by
  unfold readFour
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem shift_identity : ∀ x : Fin 16, Formula.times 5 x.val =
    (if x.val.testBit 0 then 2 else 0) ^^^ (if x.val.testBit 1 then 4 else 0) ^^^
    (if x.val.testBit 2 then 8 else 0) ^^^ (if x.val.testBit 3 then 3 else 0) := by
  decide +kernel

omit [CharP k 2] in
theorem read_bit (b : Bool) (i : ℕ) (hi : i < 4) :
    readFour a (if b then 2^i else 0) = if b then a^i else 0 := by
  cases b
  · simp [readFour]
  exact read_power a i hi

variable (poly : a^4 = 1+a)

include poly in
theorem read_times {x : ℕ} (hx : x < 16) :
    readFour a (Formula.times 5 x) = a * readFour a x := by
  have high : readFour a 3 = a^4 := by
    rw [show 3 = (2^0 ^^^ 2^1 : ℕ) by decide,read_xor,read_power a 0 (by decide),
      read_power a 1 (by decide),pow_zero,pow_one,poly]
  have last (b : Bool) :
      readFour a (if b then 3 else 0) = if b then a^4 else 0 := by
    cases b
    · simp [readFour]
    exact high
  have e := shift_identity ⟨x,hx⟩
  change Formula.times 5 x = _ at e
  rw [e,read_xor,read_xor,read_xor,last]
  have gen (i : ℕ) (hi : i < 4) :
      (if x.testBit i then a^(i+1) else 0) = a * (if x.testBit i then a^i else 0) := by
    split <;> simp [pow_succ']
  rw [show 2 = (2:ℕ)^1 by decide,show 4 = (2:ℕ)^2 by decide,show 8 = (2:ℕ)^3 by decide]
  simp only [read_bit a _ 1 (by decide),read_bit a _ 2 (by decide),read_bit a _ 3 (by decide)]
  change (if x.testBit 0 then a^1 else 0) + (if x.testBit 1 then a^2 else 0) +
    (if x.testBit 2 then a^3 else 0) + (if x.testBit 3 then a^4 else 0) = _
  rw [gen 0 (by decide),gen 1 (by decide),gen 2 (by decide),gen 3 (by decide)]
  simp [readFour,Finset.sum_range_succ,mul_add]


end
end ACSP.Hurwitz.FiniteModel
