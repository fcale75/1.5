import ACSP.FiniteFourier
import Mathlib.FieldTheory.Finite.Basic

/-!
# Constant quadratic Gauss sums force characteristic two

Fourier inversion counts the roots of x² = r. If the quadratic
sums are constant away from zero, this count is the same for one
and for a nonsquare.
-/
namespace ACSP.Residue
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k] (ψ : F → kˣ)

def quadratic (a : F) : k := ∑ x, (ψ (a*x^2) : k)

theorem roots [DecidableEq F] (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1)
    (r : F) :
    (∑ a, (ψ (a*(-r)) : k) * quadratic ψ a) =
      ∑ x : F, if x^2 = r then (Fintype.card F : k) else 0 := by
  simp only [quadratic,Finset.mul_sum,← Units.val_mul,← add,← mul_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [orthogonal ψ add nt,add_comm,← sub_eq_add_neg]
  simp only [sub_eq_zero]

theorem constant_quadratic (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1)
    (odd : ringChar F ≠ 2) (card : (Fintype.card F : k) ≠ 0)
    (same : ∀ a b, a ≠ 0 → b ≠ 0 → quadratic ψ a = quadratic ψ b) : (2:k) = 0 := by
  classical
  obtain ⟨r,hr⟩ := FiniteField.exists_nonsquare (F := F) odd
  have nr : r ≠ 0 := fun e => hr (e ▸ IsSquare.zero)
  have h : (∑ a, (ψ (a*(-r)) : k) * quadratic ψ a) =
      ∑ a, (ψ (a*(-1)) : k) * quadratic ψ a := by
    apply Fintype.sum_equiv (Equiv.mulRight₀ r nr)
    intro a
    change _ = (ψ (a*r*(-1)) : k) * quadratic ψ (a*r)
    rw [mul_neg_one,mul_neg]
    by_cases z : a = 0
    · rw [z,zero_mul]
    rw [same a (a*r) z (mul_ne_zero z nr)]
  rw [roots ψ add nt,roots ψ add nt] at h
  have none (x : F) : x^2 ≠ r := fun e => hr ⟨x,by rw [← e,pow_two]⟩
  have diff : (1:F) ≠ -1 := by
    intro e
    apply odd
    apply CharP.ringChar_of_prime_eq_zero Nat.prime_two
    simpa only [Nat.cast_ofNat,one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp e
  have pair (x : F) : (if x^2 = 1 then (Fintype.card F : k) else 0) =
      (if x = 1 then (Fintype.card F : k) else 0) +
      (if x = -1 then (Fintype.card F : k) else 0) := by
    by_cases e : x = 1
    · simp [e,diff]
    simp [sq_eq_one_iff,e]
  simp only [none,ite_false,Finset.sum_const_zero,pair,Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact (mul_eq_zero.mp (show (2:k) * Fintype.card F = 0 by rw [two_mul,h.symm])).resolve_right card

end
end ACSP.Residue
