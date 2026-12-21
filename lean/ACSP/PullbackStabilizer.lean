import ACSP.FirstBundle

/-! # Which translations preserve the pullback under multiplication? -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

theorem square_M (a b : X) :
    D.functions.Same (move D.M a * move D.M b) (move D.M (a+b) * D.M) := by
  have m : D.M = D.N^4 := by
    unfold M
    rw [show 4 = 2*2 by decide,pow_mul,pow_two,pow_two]
  rw [m,move_pow,move_pow,move_pow,← mul_pow,← mul_pow]
  exact (D.square a b).powers 4

theorem multiple_power (j : ℕ) :
    D.functions.Same (multiple D.M j) (D.M^(j^2)) :=
  D.power j

theorem translate_power (n : ℕ) (x : X) :
    D.functions.Same (move D.M x ^ n * D.M) (move D.M (n • x) * D.M^n) := by
  induction n with
  | zero =>
    rw [zero_smul,move_zero,pow_zero,pow_zero,one_mul,mul_one]
    exact same_self _ _
  | succ n ih =>
    have h := D.functions.same_mul ih (same_self D.functions (move D.M x))
    rw [mul_right_comm,mul_right_comm (move D.M (n • x)),← pow_succ] at h
    rw [add_smul,one_smul,pow_succ' D.M,← mul_assoc (move D.M (n • x + x))]
    exact h.chain (D.functions.same_mul (D.square_M _ _) (same_self _ _))

theorem stabilizer_multiple (j : ℕ) (x : X) :
    D.functions.Same (move (multiple D.M j) x) (multiple D.M j) ↔
      D.functions.Same (move D.M (j^2 • x)) D.M := by
  have sym := D.multiple_power j
  have h := D.translate_power (j^2) x
  constructor
  · intro t
    have e := (sym.reverse.moved x).chain (t.chain sym)
    rw [move_pow] at e
    have u := h.reverse.chain (D.functions.same_mul e (same_self _ D.M))
    rw [mul_comm (D.M^(j^2))] at u
    exact u.cancel_right
  · intro t
    have u := h.chain (D.functions.same_mul t (same_self _ _))
    rw [mul_comm D.M (D.M^(j^2))] at u
    apply (sym.moved x).chain
    rw [move_pow]
    exact u.cancel_right.chain sym.reverse

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
