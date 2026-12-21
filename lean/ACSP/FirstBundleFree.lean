import ACSP.FirstBundle

/-! # The fourth power has a section nonzero at each prescribed point -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

theorem nonzero_at (x : X) : ∃ y : D.Y, D.functions.value D.M x y ≠ 0 := by
  let _ := D.functions.top
  let _ := D.functions.irr
  obtain ⟨z,hz⟩ := D.nz
  have op := D.functions.open_nonzero D.s
  obtain ⟨a,h₁,h₂⟩ := nonempty_preirreducible_inter
    (op.preimage (D.functions.plus x)) (op.preimage (D.functions.minus x))
    ⟨z-x,show D.s.val (x+(z-x)) ≠ 0 by rwa [show x+(z-x)=z by abel]⟩
    ⟨x-z,show D.s.val (x-(x-z)) ≠ 0 by rwa [sub_sub_cancel]⟩
  have iso : D.functions.Same (move D.N a * move D.N (-a)) (D.N * D.N) := by
    simpa only [add_neg_cancel,move_zero] using D.square a (-a)
  obtain ⟨t,ht⟩ := D.functions.transport iso
    (D.functions.tensor (D.functions.shift D.s a) (D.functions.shift D.s (-a)))
  have nz : t.val x ≠ 0 := by
    rw [ne_eq,ht x]
    change D.s.val (x+a) * D.s.val (x + -a) ≠ 0
    rw [← sub_eq_add_neg]
    exact mul_ne_zero h₁ h₂
  exact ⟨D.functions.tensor t t,mul_ne_zero nz nz⟩

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
