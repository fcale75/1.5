import ACSP.FirstBundle

/-! # Sections nonvanishing at a given point on the first factor -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

theorem free_multiple (j : ℕ) (x : X) :
    ∃ s : D.functions.sections (multiple D.M j), s.val x ≠ 0 := by
  let _ := D.functions.top
  let _ := D.functions.irr
  let y := j • x
  obtain ⟨z,hz⟩ := D.nz
  have op := D.functions.open_nonzero D.s
  obtain ⟨a,h₁,h₂⟩ := nonempty_preirreducible_inter
    (op.preimage (D.functions.plus y)) (op.preimage (D.functions.minus y))
    ⟨z-y,show D.s.val (y+(z-y)) ≠ 0 by rwa [show y+(z-y)=z by abel]⟩
    ⟨y-z,show D.s.val (y-(y-z)) ≠ 0 by rwa [sub_sub_cancel]⟩
  have iso : D.functions.Same (move D.N a * move D.N (-a)) (D.N * D.N) := by
    simpa only [add_neg_cancel,move_zero] using D.square a (-a)
  obtain ⟨t,ht⟩ := D.functions.transport iso
    (D.functions.tensor (D.functions.shift D.s a) (D.functions.shift D.s (-a)))
  have ne : t.val y ≠ 0 := by
    rw [ne_eq,ht y]
    change D.s.val (y+a) * D.s.val (y + -a) ≠ 0
    rw [← sub_eq_add_neg]
    exact mul_ne_zero h₁ h₂
  exact ⟨multiplyPull D.functions D.M j (D.regular_nsmul j)
    (D.functions.tensor t t),mul_ne_zero ne ne⟩

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
