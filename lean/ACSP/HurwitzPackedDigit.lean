import ACSP.HurwitzColumnEntries

/-! # Reading one entry of a packed sum -/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

def entryDigit (d j m : ℕ) := readDigit a d (digitAt d m j)

theorem entry_add (d j x y : ℕ) :
    entryDigit a d j (x ^^^ y) = entryDigit a d j x + entryDigit a d j y := by
  unfold entryDigit readDigit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [digit_bit d _ j i (Finset.mem_range.mp hi),Nat.testBit_xor]
  cases x.testBit (j*d+i) <;> cases y.testBit (j*d+i) <;> simp [CharTwo.add_self_eq_zero]

omit [CharP k 2] in
theorem entry_zero (d j : ℕ) : entryDigit a d j 0 = 0 := by
  simp [entryDigit,readDigit,digitAt]

theorem entry_fold (d j n : ℕ) (f : ℕ → ℕ) :
    entryDigit a d j ((List.range n).foldl (fun s i => s ^^^ f i) 0) =
      ∑ i ∈ Finset.range n, entryDigit a d j (f i) := by
  induction n with
  | zero => simp [entry_zero]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Finset.sum_range_succ,entry_add,ih]

omit [CharP k 2] in
theorem entry_shift {d m : ℕ} (hm : m < 2^d) (j l : ℕ) :
    entryDigit a d j (m <<< (d*l)) = if l = j then readDigit a d m else 0 := by
  rw [Nat.mul_comm d l,entryDigit,readDigit]
  rcases lt_trichotomy l j with lt|rfl|gt
  · rw [ite_eq_right lt.ne]
    apply Finset.sum_eq_zero
    intro i hi
    have h := Nat.mul_le_mul_right d lt
    rw [Nat.succ_mul] at h
    have le : d ≤ j*d+i-l*d := by omega
    have bound := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) le)
    rw [digit_bit d _ j i (Finset.mem_range.mp hi)]
    simp [Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow bound]
  · rw [ite_eq_left rfl,readDigit]
    apply Finset.sum_congr rfl
    intro i hi
    rw [digit_bit d _ l i (Finset.mem_range.mp hi)]
    simp [Nat.testBit_shiftLeft]
  rw [ite_eq_right gt.ne']
  apply Finset.sum_eq_zero
  intro i hi
  have h := Nat.mul_le_mul_right d gt
  rw [Nat.succ_mul] at h
  have lt := lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp hi) _) h
  rw [digit_bit d _ j i (Finset.mem_range.mp hi)]
  simp [Nat.testBit_shiftLeft,not_le.mpr lt]

end
end ACSP.Hurwitz.FiniteModel
