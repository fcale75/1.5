import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.OrderOfElement

/-!
# A generator for detecting large odd order

At an odd rational prime p the integer (1+p)^(p^m) has the form
1+p^(m+1)u with u prime to p. Thus it suffices to know the value
of the character on this one element of the principal layer.
-/
namespace ACSP.TwoLines
variable {p : ℕ} [hp : Fact p.Prime]

theorem unit_generator (odd : Odd p) (m : ℕ) :
    ∃ u : ℕ, ¬p ∣ u ∧ (1+p)^(p^m) = 1 + p^(m+1)*u := by
  have prime := hp.out
  have gt : 1 < 1+p := Nat.lt_add_of_pos_right prime.pos
  have nd : ¬p ∣ 1+p := fun h =>
    prime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr h)
  have eq : padicValNat p ((1+p)^(p^m)-1) = m+1 := by
    have e := padicValNat.pow_sub_pow odd gt (by simp) nd (pow_ne_zero m prime.ne_zero)
    simpa [padicValNat.self prime.one_lt,padicValNat.prime_pow,add_comm] using e
  have nz : (1+p)^(p^m)-1 ≠ 0 := Nat.sub_ne_zero_of_lt
    (by simpa using Nat.pow_lt_pow_left gt (pow_ne_zero m prime.ne_zero))
  obtain ⟨u,hu⟩ := (padicValNat_dvd_iff_le (p := p) nz).mpr eq.ge
  refine ⟨u,?_,by omega⟩
  intro du
  have big : p^(m+1+1) ∣ (1+p)^(p^m)-1 := by
    rw [hu,pow_succ]
    exact mul_dvd_mul_left _ du
  have h := (padicValNat_dvd_iff_le nz).mp big
  omega

theorem order_from_power {H : Type} [Group H] {x : H} {m : ℕ}
    (nt : x^(p^m) ≠ 1) (endp : (x^(p^m))^p = 1) : orderOf x = p^(m+1) := by
  rw [← pow_mul,← pow_succ] at endp
  obtain ⟨n,le,eq⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_iff_pow_eq_one.mpr endp)
  rcases le.eq_or_lt with e|h
  · rw [eq,e]
  exact (nt (orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ pow_dvd_pow p (Nat.le_of_lt_succ h)))).elim

end ACSP.TwoLines
