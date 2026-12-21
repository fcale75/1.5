import ACSP.BinaryResidueDifference

/-! # The square class of the discriminant over a place above two -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2]
local notation "π" => residue R

/-- If X²-X+1 is irreducible on reduction, every monic quadratic
irreducible on reduction has discriminant minus three times a square. -/
theorem discriminant {T N : R} (good : ∀ x : R, IsUnit (x^2 - T*x + N))
    (cube : ∀ x : ResidueField R, x^2 - x + 1 ≠ 0) :
    ∃ w : R, 4*N-T^2 = 3*w^2 := by
  have irr (x : ResidueField R) : x^2 - π T*x + π N ≠ 0 := by
    obtain ⟨r,rfl⟩ := residue_surjective x
    simpa only [map_add,map_sub,map_pow,map_mul] using
      (residue_ne_zero_iff_isUnit _).mpr (good r)
  obtain ⟨x,hx⟩ := residue_difference irr cube
  have two : (2 : ResidueField R) = 0 := by simpa using CharP.cast_eq_zero (ResidueField R) 2
  have three : π 3 = 1 := by rw [map_ofNat,show (3 : ResidueField R) = 2+1 by norm_num,two,zero_add]
  have nt : π T ≠ 0 := by
    intro h
    apply irr x
    rw [hx,h,zero_pow (by decide : 2 ≠ 0),sub_zero,← two_mul,two,zero_mul]
  obtain ⟨c,hc⟩ := ((residue_ne_zero_iff_isUnit _).mp (show π 3 ≠ 0 by rw [three]; exact one_ne_zero)).exists_right_inv
  let b := c*(T^2-N)
  have eq : 3*b = T^2-N := by rw [show 3*b = 3*c*(T^2-N) by unfold b; ring,hc,one_mul]
  have eb := congrArg π eq
  rw [map_mul,three,one_mul,map_sub,map_pow] at eb
  obtain ⟨r,hr⟩ := LocalHamilton.lift_quadratic (-T) b x
    (by rw [map_neg,eb]; linear_combination hx)
    (by rw [two,zero_mul,zero_add,map_neg]; exact neg_ne_zero.mpr nt)
  exact ⟨T-2*r,by linear_combination 4*eq - 12*hr⟩

end
end ACSP.LocalQuaternion

