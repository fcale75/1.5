import ACSP.HurwitzReadFour

/-!
# Multiplication and the fourth power on four bits

A product is the sum of the iterates of multiplication by a
selected by the bits of the second input.
-/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

variable (poly : a^4 = 1+a)

theorem times_bound {x : ℕ} (hx : x < 16) : Formula.times 5 x < 16 :=
  (show ∀ n : Fin 16, Formula.times 5 n.val < 16 by decide +kernel) ⟨x,hx⟩

theorem root_bound (n : ℕ) : Formula.root 5 n < 16 := by
  induction n with
  | zero => decide
  | succ n ih => exact times_bound ih

include poly in
theorem read_root (n : ℕ) : readFour a (Formula.root 5 n) = a^n := by
  induction n with
  | zero => exact read_power a 0 (by decide)
  | succ n ih => rw [Formula.root,read_times a poly (root_bound _),ih,pow_succ']

include poly in
theorem read_iterate {x : ℕ} (hx : x < 16) (i : ℕ) :
    ((Formula.times 5)^[i]) x < 16 ∧
    readFour a (((Formula.times 5)^[i]) x) = a^i * readFour a x := by
  induction i with
  | zero => simp [hx]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨times_bound ih.1,by rw [read_times a poly ih.1,ih.2,pow_succ',mul_assoc]⟩

theorem product_bound {x y : ℕ} (hx : x < 16) (hy : y < 16) :
    product16 x y < 16 :=
  (show ∀ n m : Fin 16, product16 n.val m.val < 16 by decide +kernel) ⟨x,hx⟩ ⟨y,hy⟩

include poly in
theorem read_product {x : ℕ} (hx : x < 16) (y : ℕ) :
    readFour a (product16 x y) = readFour a x * readFour a y := by
  let step (s i : ℕ) := if y.testBit i then s ^^^ ((Formula.times 5)^[i]) x else s
  have h (d : ℕ) : readFour a ((List.range d).foldl step 0) =
      readFour a x * ∑ i ∈ Finset.range d, if y.testBit i then a^i else 0 := by
    induction d with
    | zero => simp [readFour]
    | succ d ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        Finset.sum_range_succ,mul_add]
      unfold step at *
      split
      · rw [read_xor,ih,(read_iterate a poly hx d).2,mul_comm (a^d)]
      rw [ih,mul_zero,add_zero]
  exact h 4

include poly in
theorem read_fourth {x : ℕ} (hx : x < 16) :
    readFour a (fourth16 x) = readFour a x ^ 4 := by
  unfold fourth16
  dsimp only
  rw [read_product a poly (product_bound hx hx),read_product a poly hx]
  ring


end
end ACSP.Hurwitz.FiniteModel
