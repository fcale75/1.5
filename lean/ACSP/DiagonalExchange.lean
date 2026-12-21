import ACSP.StandardSlice

/-!
# Weyl elements and the quadratic sum

For a diagonal matrix B = diag(s,1) write w(s) for the matrix
with off-diagonal blocks -B and B⁻¹. Two identities will compare
the quadratic sums for s and for s times a unit.
-/
namespace ACSP.Sp.Gauss
open Matrix Parameter Weil
open scoped Matrix
noncomputable section

variable {P : Type} [Field P]

abbrev Plane (P : Type) := Fin 2 → P
abbrev G (P : Type) [Field P] := GroupSp (Fin 2) P

def D (s : Pˣ) : Matrix (Fin 2) (Fin 2) P := diagonal ![s.val,1]

theorem sym (s : Pˣ) : (D s).IsSymm := isSymm_diagonal _

theorem dmul (s t : Pˣ) : D s * D t = D (s*t) := by
  unfold D
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem done : D (1 : Pˣ) = 1 := by
  have h : (![(1:P),1] : Plane P) = fun _ => 1 := by funext i; fin_cases i <;> rfl
  simp [D,h,diagonal_one]

def up (s : Pˣ) : G P := upper (D s) (sym s)
def down (s : Pˣ) : G P := upper (-D s) (sym s).neg
def w (s : Pˣ) : G P := down s * lower (D s⁻¹) (sym s⁻¹) * down s

theorem matrix (s : Pˣ) : (w s).val = fromBlocks 0 (-D s) (D s⁻¹) 0 := by
  change fromBlocks 1 (-D s) 0 1 * fromBlocks 1 0 (D s⁻¹) 1 * fromBlocks 1 (-D s) 0 1 = _
  simp [fromBlocks_multiply,dmul,done]

theorem relation (s t : Pˣ) : w (s*t) * w t = w s * w 1 := by
  apply Subtype.ext
  change (w (s*t)).val * (w t).val = (w s).val * (w 1).val
  rw [matrix,matrix,matrix,matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,dmul,
    mul_inv_cancel_right,inv_one,mul_one,_root_.mul_inv_rev]
  rw [mul_right_comm,inv_mul_cancel,one_mul]

theorem bruhat (s : Pˣ) : w s * up s * w s = down s * w s * down s := by
  apply Subtype.ext
  change (w s).val * fromBlocks 1 (D s) 0 1 * (w s).val =
    fromBlocks 1 (-D s) 0 1 * (w s).val * fromBlocks 1 (-D s) 0 1
  rw [matrix]
  simp [fromBlocks_multiply,dmul,done]

theorem exchange (s : Pˣ) (a b : Plane P) :
    act (w s) (Sum.elim a b) = Sum.elim (-(D s *ᵥ b)) (D s⁻¹ *ᵥ a) := by
  rw [act,matrix]
  simp [fromBlocks_mulVec,neg_mulVec]

theorem flip (s : Pˣ) : w 1 * down s = lower (D s) (sym s) * w 1 := by
  apply Subtype.ext
  change (w 1).val * fromBlocks 1 (-D s) 0 1 = fromBlocks 1 0 (D s) 1 * (w 1).val
  rw [matrix]
  simp [done,fromBlocks_multiply]

end
end ACSP.Sp.Gauss
