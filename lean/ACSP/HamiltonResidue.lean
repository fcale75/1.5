import ACSP.HamiltonNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The binary norm in residue characteristic two

In odd residue degree the binary norm vanishes only at the origin.
In even degree a cube root of unity gives a simple zero.
-/
namespace ACSP.LocalHamilton
noncomputable section
variable {k : Type} [Field k] [Finite k] [CharP k 2] {f : ℕ}

theorem no_root (card : Nat.card k = 2^f) (odd : Odd f) (x : k) : binary x 1 ≠ 0 := by
  intro h
  have h₂ : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have e : x ^ 2 = x + 1 := by
    unfold binary at h
    linear_combination h - h₂
  have fourth : x ^ 4 = x := by
    rw [show 4 = 2 * 2 by rfl,pow_mul,e,add_sq,h₂,e]
    linear_combination h₂
  have fixed (n : ℕ) : x ^ (4^n) = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,fourth]
  let _ := Fintype.ofFinite k
  have frob := FiniteField.pow_card x
  obtain ⟨n,rfl⟩ := odd
  rw [← Nat.card_eq_fintype_card,card,pow_succ,pow_mul,pow_mul (2:ℕ),
    show (2:ℕ)^2 = 4 by decide,fixed,e] at frob
  exact one_ne_zero (add_eq_left.mp frob)

theorem no_binary_zero (card : Nat.card k = 2^f) (odd : Odd f)
    {a b : k} (h : binary a b = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simpa [binary] using h
  exfalso
  apply no_root card odd (a/b)
  rw [div_eq_inv_mul,← inv_mul_cancel₀ hb,binary_scale,h,mul_zero]

theorem has_root (card : Nat.card k = 2^f) (even : Even f) :
    ∃ x : k, binary x 1 = 0 := by
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite kˣ
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have dvd : 3 ∣ Fintype.card kˣ := by
    rw [← Nat.card_eq_fintype_card,Nat.card_units,card]
    obtain ⟨n,rfl⟩ := even
    rw [← two_mul,pow_mul]
    simpa only [one_pow] using ((show Nat.ModEq 3 1 (2^2) by decide).pow n).dvd'
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 3 dvd
  have nz : x.val - 1 ≠ 0 := by
    intro e
    have h : x = 1 := Units.ext (sub_eq_zero.mp e)
    simp [h] at hx
  have h3 : x.val^3 = 1 := by
    exact congrArg Units.val (show x^3 = 1 by rw [← hx,pow_orderOf_eq_one])
  refine ⟨x.val, (mul_eq_zero.mp (show (x.val-1)*binary x.val 1 = 0 from ?_)).resolve_left nz⟩
  unfold binary
  rw [sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq]
  have h₂ : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  linear_combination h3 + (x.val^2 + x.val + 1)*h₂

end
end ACSP.LocalHamilton
