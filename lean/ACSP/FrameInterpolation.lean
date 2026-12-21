import ACSP.FrameFourthPower

/-! # A normalized section separating a point from its negative -/
namespace ACSP.Arithmetic.HamiltonSplit
noncomputable section
namespace LocalFunctions.Root
variable {k X B P : Type} [Field k] [AddCommGroup X] [AddCommGroup B] [AddCommGroup P]
    {φ : X →+ B} (D : Root k P φ)

theorem interpolate (x y : X) (h : φ (y-x) ≠ 0) :
    ∃ s : D.Y, s.val x = 1 ∧ s.val y = 0 := by
  obtain ⟨t,ht⟩ : ∃ t : D.Y, t.val y ≠ 0 := by
    by_contra! hz
    exact D.fourthPower.freeM y (LinearMap.ext hz)
  have witness : ∃ s : D.Y, s.val x ≠ 0 ∧ s.val y = 0 := by
    by_contra! bad
    have prop (s : D.Y) : t.val y * s.val x = s.val y * t.val x := by
      apply sub_eq_zero.mp
      change ((t.val y • s - s.val y • t : D.Y).val x) = 0
      by_contra ne
      apply bad _ ne
      change t.val y * s.val y - s.val y * t.val y = 0
      rw [mul_comm,sub_self]
    obtain ⟨u,hu⟩ : ∃ u : D.Y, u.val x ≠ 0 := by
      by_contra! hz
      exact D.fourthPower.freeM x (LinearMap.ext hz)
    have nt : t.val x ≠ 0 := by
      intro z
      exact mul_ne_zero ht hu ((prop u).trans (by rw [z,mul_zero]))
    apply h
    apply D.fourthPower.kernel
    intro s
    change s.val x = 0 ↔ s.val y = 0
    rw [← mul_eq_zero_iff_left ht,prop, mul_eq_zero,or_iff_left nt]
  obtain ⟨s,hx,hy⟩ := witness
  refine ⟨(s.val x)⁻¹ • s,?_,?_⟩
  · exact inv_mul_cancel₀ hx
  · change (s.val x)⁻¹ * s.val y = 0
    rw [hy,mul_zero]

theorem opposite_values (ker : ∀ x, φ x = 0 → x = 0) (x : X)
    (odd : ∃ n : ℕ, (2*n+1) • x = 0) (nz : x ≠ 0) :
    ∃ s : D.Y, s.val x = 1 ∧ s.val (-x) = 0 := by
  apply D.interpolate
  intro eq
  have neg := sub_eq_zero.mp (ker _ eq)
  have two : (2 : ℕ) • x = 0 := by
    rw [two_smul,← neg_add_cancel x]
    exact congrArg (· + x) neg.symm
  obtain ⟨n,hn⟩ := odd
  rw [add_smul,mul_comm,mul_smul,two,smul_zero,zero_add,one_smul] at hn
  exact nz hn

end LocalFunctions.Root
end
end ACSP.Arithmetic.HamiltonSplit
