import ACSP.HurwitzReadDigit

/-! # Reading a column in blocks of binary coefficients -/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)
variable {V : Type} [AddCommGroup V] [Module k V] (b : ℕ → V)

def unpackBits (m x : ℕ) : V :=
  ∑ i ∈ Finset.range m, if x.testBit i then b i else 0

def PowerBlocks (n r : ℕ) : Prop :=
  ∀ j < n, ∀ i < r, b (j*r+i) = a^i • b (j*r)

include k in
theorem unpack_xor (m x y : ℕ) :
    unpackBits b m (x ^^^ y) = unpackBits b m x + unpackBits b m y := by
  unfold unpackBits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  have e : b i + b i = 0 := by
    rw [← two_smul k,show (2 : k) = 0 from CharP.cast_eq_zero k 2,zero_smul]
  cases x.testBit i <;> cases y.testBit i <;> simp [e]

variable {n r : ℕ} (hb : PowerBlocks a b n r)
include hb
omit [CharP k 2]

theorem unpack_blocks (x : ℕ) :
    unpackBits b (n*r) x =
      ∑ j ∈ Finset.range n, readDigit a r (digitAt r x j) • b (j*r) := by
  induction n with
  | zero => simp [unpackBits]
  | succ n ih =>
    have prev := ih (fun j hj => hb j (by omega))
    unfold unpackBits at *
    rw [Nat.succ_mul,Finset.sum_range_add,prev,Finset.sum_range_succ,readDigit,Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [digit_bit r x n i (Finset.mem_range.mp hi),hb n (by omega) i (Finset.mem_range.mp hi)]
    split <;> simp

theorem unpack_shift {y j : ℕ} (hy : y < 2^r) (hj : j < n) :
    unpackBits b (n*r) (y <<< (j*r)) = readDigit a r y • b (j*r) := by
  let s := (Finset.range r).image (fun i => j*r+i)
  have sub : s ⊆ Finset.range (n*r) := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have le := Nat.mul_le_mul_right r hj
    rw [Nat.succ_mul] at le
    exact Finset.mem_range.mpr (lt_of_lt_of_le
      (Nat.add_lt_add_left (Finset.mem_range.mp hl) _) le)
  rw [unpackBits,← Finset.sum_subset sub]
  · unfold s
    rw [Finset.sum_image (by intro x _ z _ h; exact Nat.add_left_cancel h),
      readDigit,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hb j hj i (Finset.mem_range.mp hi)]
    simp [Nat.testBit_shiftLeft,ite_smul]
  intro i _ off
  by_cases h : j*r ≤ i
  · have le : r ≤ i-j*r := by
      by_contra! lt
      exact off (Finset.mem_image.mpr ⟨i-j*r,Finset.mem_range.mpr lt,by omega⟩)
    have bound := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) le)
    simp [Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow bound]
  simp [Nat.testBit_shiftLeft,h]

end
end ACSP.Hurwitz.FiniteModel
