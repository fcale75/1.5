import ACSP.DepthGrowth

/-! # Determining the multiplicities from the first rank and two cyclic spans -/
namespace ACSP.Sp.Parameter.Depth
noncomputable section

theorem multiplicity {Q a : ℕ} {h b : ℕ → ℕ}
    (formula : ∀ j : ℕ, 0 < j →
      h j = a + (Q^j-1)/2*b (j%2) + (Q^(j-1)-1)/2*b ((j-1)%2))
    (small : h 1 < (Q-1)/2 * 3)
    (bound : h 2 + 2 * jump Q ≤ h 3)
    (pos : 0 < jump Q) : b 1 = 2 := by
  have one := formula 1 (by decide)
  have two := formula 2 (by decide)
  have three := formula 3 (by decide)
  norm_num at one two three
  have upper : b 1 < 3 := by
    by_contra! ge
    have := Nat.mul_le_mul_left ((Q-1)/2) ge
    omega
  by_contra bad
  have le : b 1 ≤ 1 := by omega
  have aux : (Q^3-1)/2 = (Q-1)/2 + jump Q := by unfold jump at *; omega
  rw [aux,add_mul] at three
  have := Nat.mul_le_mul_left (jump Q) le
  omega

theorem closed_dimensions {Q a : ℕ} {h b : ℕ → ℕ}
    (formula : ∀ j : ℕ, 0 < j →
      h j = a + (Q^j-1)/2*b (j%2) + (Q^(j-1)-1)/2*b ((j-1)%2))
    (two : b 1 = 2) (same : b 0 = b 1) (odd : Odd Q) (j : ℕ) (pos : 0 < j) :
    h j + 2 = (Q+1) * Q^(j-1) + a := by
  have e (n : ℕ) : b (n%2) = 2 := by
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h'|h'
    · rw [h',same,two]
    rw [h',two]
  have p (n : ℕ) : (Q^n-1)/2*2 + 1 = Q^n := by
    obtain ⟨m,hm⟩ := (show Odd (Q^n) from odd.pow)
    omega
  rw [formula j pos,e,e,add_mul,one_mul,← pow_succ',Nat.sub_add_cancel pos]
  have := p j
  have := p (j-1)
  omega

end
end ACSP.Sp.Parameter.Depth
