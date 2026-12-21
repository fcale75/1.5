import ACSP.UnitReduction

/-!
# A uniform bound from one nontorsion local unit

Take m so that b^(p−1) is nontrivial modulo p^(m+1). In a
simultaneous cyclic quotient write b as the i-th power of a
generator. Then p^m does not divide i. If a power of b of
exponent prime to p is killed, the p-part of the character order
is bounded by p^m. This avoids using a p-adic logarithm.
-/
namespace ACSP.TwoLines.LocalUnits
open PadicInt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k]

theorem bound_at {b : ℤ_[p]ˣ} {m : ℕ} (detect : red p (m+1) (b^(p-1)) ≠ 1)
    (odd : p ≠ 2) {χ : ℤ_[p]ˣ →* kˣ} (lc : IsLocallyConstant χ)
    {c : ℕ} (cop : ¬ p ∣ c) (kill : χ b ^ c = 1) (u : ℤ_[p]ˣ) :
    orderOf (χ u) ≤ p^m * (p-1) := by
  obtain ⟨g,n,exp,gen⟩ := generator odd lc (m+1)
  obtain ⟨i,hi,hi'⟩ := gen b
  have small : ¬ p^m ∣ i := by
    intro large
    apply detect
    rw [map_pow,hi',← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr (exponent g m)).trans (Nat.mul_dvd_mul large (dvd_refl _)))
  let x := χ g ^ (p-1)
  have first : x ^ (p^n) = 1 := by rw [show x = χ g ^ (p-1) from rfl,← pow_mul,mul_comm]; exact exp
  obtain ⟨e,_,ord⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_iff_pow_eq_one.mpr first)
  have second : x ^ (i*c) = 1 := by
    unfold x
    rw [← pow_mul,mul_comm, pow_mul,pow_mul,← hi,kill,one_pow]
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr second
  rw [ord] at dvd
  have di := ((hp.out.coprime_iff_not_dvd.mpr cop).pow_left e).dvd_of_dvd_mul_right dvd
  have lt : e < m := lt_of_not_ge (fun le => small ((pow_dvd_pow p le).trans di))
  have fixed : x^(p^m) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [ord]; exact pow_dvd_pow p lt.le)
  obtain ⟨a,ha,_⟩ := gen u
  apply Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt))
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [ha,← pow_mul,mul_comm a,pow_mul,mul_comm (p^m),pow_mul,fixed,one_pow]

theorem bound (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (b : ℤ_[p]ˣ) (nt : b^(p-1) ≠ 1) :
    ∃ N : ℕ, ∀ χ : ℤ_[p]ˣ →* kˣ, IsLocallyConstant χ →
      ∀ c : ℕ, ¬ p ∣ c → χ b ^ c = 1 → ∀ u, orderOf (χ u) ≤ N := by
  obtain ⟨m,hm⟩ := separates nt
  have detect : red p (m+1) (b^(p-1)) ≠ 1 :=
    fun e => hm (MonoidHom.mem_ker.mp (lower (Nat.le_succ m) (MonoidHom.mem_ker.mpr e)))
  exact ⟨_,fun _ lc _ cop kill => bound_at detect odd lc cop kill⟩

end
end ACSP.TwoLines.LocalUnits
