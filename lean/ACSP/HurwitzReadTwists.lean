import ACSP.HurwitzReadBlocks

/-! # Changing the cubic twist acts by a single scalar on a column -/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)
variable {V : Type} [AddCommGroup V] [Module k V] (b : ℕ → V)

include k in
theorem unpack_fold (m : ℕ) (f : ℕ → ℕ) (s : ℕ) :
    unpackBits b m ((List.range s).foldl (fun z i => z ^^^ f i) 0) =
      ∑ i ∈ Finset.range s, unpackBits b m (f i) := by
  induction s with
  | zero => simp [unpackBits]
  | succ s ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Finset.sum_range_succ,unpack_xor (k := k),ih]

theorem unpack_twist {p n : ℕ} (hp : p = 3 ∨ p = 5)
    (poly : a^(Formula.degree p) = 1+a) (size : count p = n*Formula.degree p)
    (hb : PowerBlocks a b n (Formula.degree p)) (square : Bool) (x : ℕ) :
    unpackBits b (count p) (changeTwist p square x) =
      (a^(if p = 3 then 1 else 5))^(if square then 1 else 2) • unpackBits b (count p) x := by
  let d := Formula.degree p
  let e := (if p = 3 then 1 else 5) * (if square then 1 else 2)
  have pos : 0 < d := by unfold d Formula.degree; split <;> decide
  let f (i : ℕ) := (((Formula.times p)^[e]) (digitAt d x i)) <<< (i*d)
  change unpackBits b (count p) ((List.range (count p/d)).foldl (fun z i => z ^^^ f i) 0) = _
  rw [unpack_fold (k := k),show count p / d = n by rw [size]; exact Nat.mul_div_cancel _ pos,
    size,unpack_blocks a b hb,Finset.smul_sum,← pow_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := digit_iterate a hp poly (digit_lt d x i) e
  unfold f
  rw [unpack_shift a b hb h.1 (Finset.mem_range.mp hi),h.2,mul_smul]

end
end ACSP.Hurwitz.FiniteModel
