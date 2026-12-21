import ACSP.ResiduePair

/-! # Even valuation and the two unit square classes -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def evenOrder (a : ℚ_[p]ˣ) : Prop := ∃ (t : ℚ_[p]ˣ) (u : ℤ_[p]ˣ), a = t^2 * units p u

theorem decompose_padic (a : ℚ_[p]ˣ) :
    ∃ (u : ℤ_[p]ˣ) (n : ℤ), a = primeUnit p ^ n * units p u := by
  rcases padic_valuation a.val with h|h
  · obtain ⟨u,n,rfl⟩ := integral_decomposition a h
    exact ⟨u,n,by rw [zpow_natCast,mul_comm]⟩
  rw [← Units.val_inv_eq_inv_val] at h
  obtain ⟨u,n,e⟩ := integral_decomposition a⁻¹ h
  exact ⟨u⁻¹,-(n:ℤ),by rw [← inv_inv a,e,mul_inv_rev,zpow_neg,zpow_natCast,map_inv]⟩

theorem odd_decomposition (a : ℚ_[p]ˣ) (na : ¬evenOrder a) :
    ∃ (t : ℚ_[p]ˣ) (u : ℤ_[p]ˣ), a = primeUnit p * (t^2 * units p u) := by
  obtain ⟨u,n,rfl⟩ := decompose_padic a
  rcases Int.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact (na ⟨primeUnit p ^ m,u,by rw [zpow_add,pow_two]⟩).elim
  exact ⟨primeUnit p ^ m,u,by rw [zpow_add,zpow_one,two_mul,zpow_add,pow_two]; ac_rfl⟩

theorem ratio_even (a b : ℚ_[p]ˣ) (ha : ¬evenOrder a) (hb : ¬evenOrder b) :
    evenOrder ((-a)⁻¹*b) := by
  obtain ⟨s,u,rfl⟩ := odd_decomposition a ha
  obtain ⟨t,v,rfl⟩ := odd_decomposition b hb
  have e : units p (-u) = -(units p u) := Units.ext (PadicInt.coe_neg _)
  refine ⟨s⁻¹*t,(-u)⁻¹*v,?_⟩
  rw [map_mul,map_inv,e,← mul_neg,← mul_neg,mul_inv_rev,mul_assoc,inv_mul_cancel_left,mul_inv,
    mul_pow,inv_pow]
  ac_rfl

theorem unit_alternative (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    (hu : ¬IsSquare (PadicInt.toZMod u.val)) (v : ℤ_[p]ˣ) :
    IsSquare (units p v) ∨ IsSquare (units p v / units p u) := by
  by_cases h : IsSquare (PadicInt.toZMod v.val)
  · exact Or.inl (residue_square_lift hp v h)
  right
  rw [← map_div]
  apply residue_square_lift hp
  rw [div_eq_mul_inv,Units.val_mul,map_mul]
  have n : ¬IsSquare (PadicInt.toZMod (u⁻¹).val) := by
    have e : PadicInt.toZMod (u⁻¹).val = (PadicInt.toZMod u.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,Units.inv_mul,map_one]
    rw [e]
    exact fun g => hu (by simpa using g.inv)
  have nz : PadicInt.toZMod v.val * PadicInt.toZMod (u⁻¹).val ≠ 0 :=
    mul_ne_zero (fun e => h (e ▸ IsSquare.zero)) (fun e => n (e ▸ IsSquare.zero))
  rw [← quadraticChar_one_iff_isSquare nz,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr h,
    quadraticChar_neg_one_iff_not_isSquare.mpr n]
  norm_num

end
end ACSP.Sp.RankOne

