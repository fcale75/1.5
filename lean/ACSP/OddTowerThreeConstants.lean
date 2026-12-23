import ACSP.DepthOddCounts

/-! # The three constants and an equality without truncated differences -/
namespace ACSP.Sp.Parameter.Depth

def ThreeConstants (Q : ℕ) (h : ℕ → ℕ) (normal : Prop) : Prop :=
  ∃ (a : ℕ) (b : ℕ → ℕ),
    (∀ j : ℕ, 0 < j → h j =
      a + (Q^j-1)/2*b (j%2) + (Q^(j-1)-1)/2*b ((j-1)%2)) ∧
    (normal → b 0 = b 1 ∧ ∀ j : ℕ, 0 < j →
      h (j+1) + Q^(j-1)*h 1 = h j + Q^(j-1)*h 2)

theorem additive_recursion (Q : ℕ) (h : ℕ → ℕ) (normal : Prop)
    (a : ℕ) (b : ℕ → ℕ)
    (eq : ∀ j : ℕ, 0 < j → h j =
      a + (Q^j-1)/2*b (j%2) + (Q^(j-1)-1)/2*b ((j-1)%2))
    (recurs : normal → b 0 = b 1 ∧ ∀ j : ℕ, 0 < j →
      h (j+1) = h j + Q^(j-1)*(h 2 - h 1)) :
    ThreeConstants Q h normal := by
  refine ⟨a,b,eq,fun n => ⟨(recurs n).1,?_⟩⟩
  have le : h 1 ≤ h 2 := by
    rw [eq 1 (by decide),eq 2 (by decide)]
    norm_num
  intro j pos
  rw [(recurs n).2 j pos,add_assoc,← mul_add,Nat.sub_add_cancel le]

end ACSP.Sp.Parameter.Depth
