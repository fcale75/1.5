import ACSP.HamiltonField
import Mathlib.FieldTheory.Finite.Basic

/-! # Integral solutions of u² - a v² = b at the good primes -/
namespace ACSP.Arithmetic
open IsLocalRing Polynomial
noncomputable section

theorem finite_binary {k : Type} [Field k] [Finite k] {a : k} (nz : a ≠ 0) (b : k)
    (two : (2:k) ≠ 0) : ∃ u v : k, u^2 - a*v^2 = b := by
  let := Fintype.ofFinite k
  have odd : ringChar k ≠ 2 := by
    intro he
    have h := CharP.cast_eq_zero k (ringChar k)
    rw [he,Nat.cast_ofNat] at h
    exact two h
  obtain ⟨u,v,h⟩ := FiniteField.exists_root_sum_quadratic
    (f := X^2 - C b) (g := C (-a) * X^2) (degree_X_pow_sub_C (by decide) _)
    (degree_C_mul_X_pow 2 (neg_ne_zero.mpr nz)) (FiniteField.odd_card_of_char_ne_two odd)
  simp only [eval_sub,eval_X,eval_C,eval_pow,eval_mul] at h
  exact ⟨u,v,by linear_combination h⟩

variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    [Finite (ResidueField R)]

theorem binary_unit {a b : R} (ha : IsUnit a) (hb : IsUnit b) (two : IsUnit (2:R)) :
    ∃ u v : R, u^2 - a*v^2 = b := by
  let π := residue R
  have t : (2:ResidueField R) ≠ 0 := by
    simpa only [map_ofNat] using (residue_ne_zero_iff_isUnit _).mpr two
  have na := (residue_ne_zero_iff_isUnit _).mpr ha
  have nb := (residue_ne_zero_iff_isUnit _).mpr hb
  obtain ⟨x,y,h⟩ := finite_binary na (π b) t
  by_cases nx : x = 0
  · have ny : y ≠ 0 := by
      intro z
      rw [nx,z] at h
      simpa [nb,π] using h.symm
    obtain ⟨c,hc⟩ := ha.exists_right_inv
    have e := congrArg π hc
    rw [map_mul,map_one] at e
    obtain ⟨v,hv⟩ := LocalHamilton.lift_quadratic 0 (b*c) y (by
      rw [nx] at h
      change y^2 + (π 0*y + π (b*c)) = 0
      rw [map_zero,map_mul]
      linear_combination -(π c) * h - y^2 * e)
      (by rw [map_zero,add_zero]; exact mul_ne_zero t ny)
    exact ⟨0,v,by linear_combination -a * hv + b * hc⟩
  obtain ⟨v,rfl⟩ := residue_surjective y
  obtain ⟨u,hu⟩ := LocalHamilton.lift_quadratic 0 (-(a*v^2+b)) x (by
    rw [map_zero,map_neg,map_add,map_mul,map_pow]
    unfold π at h
    linear_combination h)
    (by rw [map_zero,add_zero]; exact mul_ne_zero t nx)
  exact ⟨u,v,by linear_combination hu⟩

end
end ACSP.Arithmetic
