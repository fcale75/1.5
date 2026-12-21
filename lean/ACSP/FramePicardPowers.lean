import ACSP.FramePullback

/-! # Powers in a family of line bundle classes described by frames -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k P H : Type} [Field k] [AddCommGroup P] [AddCommGroup H]
    {R : LocalFunctions k P} (A : H → Frame k P)
    (add : ∀ a b, R.Same (A a * A b) (A (a+b)))

include add in
theorem powers_of_add (a : H) (n : ℕ) : R.Same ((A a)^n) (A (n • a)) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    have e := add 0 0
    rw [zero_add] at e
    apply Same.cancel_right (H := A 0)
    rw [one_mul]
    exact e.reverse
  | succ n ih =>
    rw [succ_nsmul,pow_succ]
    exact (R.same_mul ih (same_self R (A a))).chain (add _ _)

include add in
theorem multiple_of_class {F : Frame k P} {a : H} (eq : R.Same F (A a)) (n : ℕ)
    (reg : R.RegularMap R (fun x => n • x))
    (pull : R.Same (multiple (A a) n) (A (n^2 • a))) :
    R.Same (multiple F n) (F^(n^2)) := by
  have left : R.Same (multiple F n) (multiple (A a) n) := eq.pull reg
  have right := (eq.powers (n^2)).chain (powers_of_add A add a (n^2))
  exact left.chain (pull.chain right.reverse)

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
