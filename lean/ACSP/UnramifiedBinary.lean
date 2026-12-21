import ACSP.BinaryUnitNorm

/-! # Representing units by a binary form irreducible on reduction -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    [Finite (ResidueField R)]
local notation "π" => residue R

theorem unit_binary {T N t : R} (good : ∀ x : R, IsUnit (x^2 - T*x + N))
    (unit : IsUnit t) : ∃ x y : R, x^2 - T*x*y + N*y^2 = t := by
  by_cases two : IsUnit (2:R)
  · obtain ⟨c,hc⟩ := two.exists_right_inv
    let s := c*T
    have e : 2*s = T := by rw [show 2*s = 2*c*T by unfold s; ring,hc,one_mul]
    obtain ⟨x,y,h⟩ := Arithmetic.binary_unit (good s).neg unit two
    refine ⟨x+s*y,y,?_⟩
    linear_combination h + x*y*e
  have ch : ringChar (ResidueField R) = 2 := by
    have z : (2:ResidueField R) = 0 := by
      by_contra ne
      exact two ((residue_ne_zero_iff_isUnit _).mp (by rwa [map_ofNat]))
    exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime (ResidueField R) _) Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff (ResidueField R) (ringChar (ResidueField R)) 2).mp (by simpa using z))
  have nt : π T ≠ 0 := by
    intro z
    obtain ⟨r,e⟩ := (isSquare_iff_exists_sq _).mp
      (FiniteField.isSquare_of_char_two ch (-(π N)))
    obtain ⟨a,rfl⟩ := residue_surjective r
    apply (residue_ne_zero_iff_isUnit _).mpr (good a)
    rw [map_add,map_sub,map_mul,map_pow,z]
    linear_combination -e
  have nn : π N ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr (by simpa using good 0)
  have nu := (residue_ne_zero_iff_isUnit _).mpr unit
  obtain ⟨r,eq⟩ := (isSquare_iff_exists_sq _).mp
    (FiniteField.isSquare_of_char_two ch (π t / π N))
  obtain ⟨y,rfl⟩ := residue_surjective r
  have ny : π y ≠ 0 := fun h => div_ne_zero nu nn (by rw [eq,h]; simp)
  obtain ⟨x,h⟩ := LocalHamilton.lift_quadratic (-(T*y)) (N*y^2-t) 0 (by
    rw [map_sub,map_mul,map_pow]
    linear_combination -(div_eq_iff nn).mp eq)
    (by rw [mul_zero,zero_add,map_neg,map_mul]; exact neg_ne_zero.mpr (mul_ne_zero nt ny))
  exact ⟨x,y,by linear_combination h⟩

end
end ACSP.LocalQuaternion

