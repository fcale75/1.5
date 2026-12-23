import ACSP.StandardSlice

/-!
# Weyl elements and the quadratic sum

For a diagonal matrix B with entry s in position j and ones elsewhere write w(s) for the matrix
with off-diagonal blocks -B and B⁻¹. Two identities will compare
the quadratic sums for s and for s times a unit.
-/
namespace ACSP.Sp.Gauss.Coordinate
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (j : I)

variable {P : Type} [Field P]

def D (s : Pˣ) : Matrix I I P := diagonal fun i => if i = j then s.val else 1

omit [Fintype I] in
theorem sym (s : Pˣ) : (D j s).IsSymm := isSymm_diagonal _

theorem dmul (s t : Pˣ) : D j s * D j t = D j (s*t) := by
  unfold D
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [Fintype I] in
theorem done : D j (1 : Pˣ) = 1 := by
  simp [D,diagonal_one]

def up (s : Pˣ) : GroupSp I P := upper (D j s) (sym j s)
def down (s : Pˣ) : GroupSp I P := upper (-D j s) (sym j s).neg
def w (s : Pˣ) : GroupSp I P := down j s * lower (D j s⁻¹) (sym j s⁻¹) * down j s

theorem matrix (s : Pˣ) : (w j s).val = fromBlocks 0 (-D j s) (D j s⁻¹) 0 := by
  change fromBlocks 1 (-D j s) 0 1 * fromBlocks 1 0 (D j s⁻¹) 1 * fromBlocks 1 (-D j s) 0 1 = _
  simp [fromBlocks_multiply,dmul,done]

theorem relation (s t : Pˣ) : w j (s*t) * w j t = w j s * w j 1 := by
  apply Subtype.ext
  change (w j (s*t)).val * (w j t).val = (w j s).val * (w j 1).val
  rw [matrix j,matrix j,matrix j,matrix j,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,dmul j,
    mul_inv_cancel_right,inv_one,mul_one,_root_.mul_inv_rev]
  rw [mul_right_comm,inv_mul_cancel,one_mul]

theorem bruhat (s : Pˣ) : w j s * up j s * w j s = down j s * w j s * down j s := by
  apply Subtype.ext
  change (w j s).val * fromBlocks 1 (D j s) 0 1 * (w j s).val =
    fromBlocks 1 (-D j s) 0 1 * (w j s).val * fromBlocks 1 (-D j s) 0 1
  rw [matrix j]
  simp [fromBlocks_multiply,dmul,done]

theorem exchange (s : Pˣ) (a b : (I → P)) :
    act (w j s) (Sum.elim a b) = Sum.elim (-(D j s *ᵥ b)) (D j s⁻¹ *ᵥ a) := by
  rw [act,matrix j]
  simp [fromBlocks_mulVec,neg_mulVec]

theorem flip (s : Pˣ) : w j 1 * down j s = lower (D j s) (sym j s) * w j 1 := by
  apply Subtype.ext
  change (w j 1).val * fromBlocks 1 (-D j s) 0 1 = fromBlocks 1 0 (D j s) 1 * (w j 1).val
  rw [matrix j]
  simp [done j,fromBlocks_multiply]

end
end ACSP.Sp.Gauss.Coordinate

