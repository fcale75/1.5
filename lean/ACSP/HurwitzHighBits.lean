import ACSP.HurwitzReadProduct

/-!
# The high four bits of each column

The final basis vector is the mass at zero in the lower
submodule. Thus for index 63 we read coefficient zero of
the inverse matrix. Index zero itself is excluded, since
the presentation determines that column separately.
-/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

def chunk (n j : ℕ) : ℕ := (n >>> (4*j)) &&& 15

theorem chunk_lt (n j : ℕ) : chunk n j < 16 := by
  unfold chunk
  rw [show 15 = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem chunk_bit (n j i : ℕ) (hi : i < 4) :
    (chunk n j).testBit i = n.testBit (4*j+i) := by
  rw [chunk,show 15 = 2^4-1 by decide,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight]

def lastTest (i : ℕ) : Bool :=
  decide (∀ g : Bool, chunk (forwardColumn large g i) 63 =
    product16 (product16 (Formula.root 5 10)
      (fourth16 (chunk (inverseMass g) (i/4%63)))) (2^(i%4)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem tested_last : (List.range' 4 252).all lastTest = true := by decide +kernel

theorem high_bits (g : Bool) (i : ℕ) (hi : i < 256) (lo : 4 ≤ i) :
    chunk (largeColumn g i) 63 =
    product16 (product16 (Formula.root 5 10)
      (fourth16 (chunk (inverseMass g) (i/4%63)))) (2^(i%4)) := by
  have mem : i ∈ List.range' 4 252 := by
    simp [List.mem_range']
    exact ⟨i-4,by omega,by omega⟩
  have h := List.all_eq_true.mp tested_last i mem
  rw [lastTest,decide_eq_true_eq] at h
  rw [← large_column g i hi]
  exact h g

theorem high_value (poly : a^4 = 1+a) (g : Bool) (i : ℕ) (hi : i < 256) (lo : 4 ≤ i) :
    readFour a (chunk (largeColumn g i) 63) =
      a^(i%4) * ((a^5)^2 * readFour a (chunk (inverseMass g) (i/4%63)) ^ 4) := by
  have h := chunk_lt (inverseMass g) (i/4%63)
  have m := product_bound h h
  have b : fourth16 (chunk (inverseMass g) (i/4%63)) < 16 := product_bound m m
  have l := product_bound (root_bound 10) b
  rw [high_bits g i hi lo,read_product a poly l,read_product a poly (root_bound 10),
    read_power a _ (by omega),read_root a poly,read_fourth a poly h,← pow_mul,mul_comm]


end
end ACSP.Hurwitz.FiniteModel
