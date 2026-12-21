import ACSP.FrameIsomorphisms

/-! # Lifting translations by torsion points to tensor powers -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

def translateLinear (R : LocalFunctions k X) (F : Frame k X) (a : X) :
    R.sections F ≃ₗ[k] R.sections (move F a) where
  toFun s := R.shift s a
  invFun s := ⟨fun y => s.val (y-a),by
    intro x
    simpa [shift,move, sub_eq_add_neg] using (R.shift s (-a)).property x⟩
  left_inv s := by ext x; simp [shift]
  right_inv s := by ext x; simp [shift]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_pow (F : Frame k X) (a : X) (n : ℕ) :
    move (F^n) a = (move F a)^n := rfl

namespace Root
variable {P B : Type} [AddCommGroup P] [AddCommGroup B] {φ : X →+ B}
    (D : Root k P φ)

theorem combine (a b : X) :
    D.functions.Same (move D.N a * move D.N b) (move D.N (a+b) * D.N) := by
  simpa only [move_zero] using (D.pairs a b (a+b) 0).mpr (by rw [map_add,map_zero,add_zero])

theorem collect (x : X) (n : ℕ) :
    D.functions.Same (move D.N x ^ (n+1)) (move D.N ((n+1 : ℕ) • x) * D.N^n) := by
  induction n with
  | zero =>
    rw [zero_add,one_smul,pow_one,pow_zero,mul_one]
    exact same_self _ _
  | succ n ih =>
    have h := D.functions.same_mul ih (same_self D.functions (move D.N x))
    rw [mul_right_comm] at h
    rw [pow_succ,add_smul,one_smul,pow_succ' D.N,← mul_assoc]
    exact h.chain (D.functions.same_mul (D.combine _ _) (same_self _ _))

theorem invariant_power {x : X} {n : ℕ} (hx : n • x = 0) :
    D.functions.Same (move (D.N^n) x) (D.N^n) := by
  rw [move_pow]
  cases n with
  | zero => rw [pow_zero,pow_zero]; exact same_self _ _
  | succ n =>
    have h := D.collect x n
    rwa [hx,move_zero,← pow_succ'] at h

theorem invariant_fourth {x : X} {n : ℕ} (hx : n • x = 0) :
    D.functions.Same (move (D.M^n) x) (D.M^n) := by
  have h := D.invariant_power hx
  unfold M L
  simp only [mul_pow, move_mul]
  exact D.functions.same_mul (D.functions.same_mul h h) (D.functions.same_mul h h)

end Root
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
