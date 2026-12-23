import ACSP.DihedralAuxiliaryPrime
import ACSP.HamiltonEverywhere
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # Square class of the discriminant at an odd division place -/
namespace ACSP.LocalQuaternion
open Hermitian Module IsLocalRing
noncomputable section

theorem no_discriminant_square {K : Type} [Field K] (two : (2 : K) ≠ 0)
    {T N : K} (irr : ∀ x : K, x^2 - T*x + N ≠ 0) : ¬ IsSquare (T^2 - 4*N) := by
  rintro ⟨y,hy⟩
  apply irr ((T+y)/2)
  field_simp
  linear_combination -hy

variable {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    [Finite (ResidueField R)]
local notation "π" => residue R

theorem odd_discriminant (two : (2 : ResidueField R) ≠ 0) {T N n : R}
    (good : ∀ x : R, IsUnit (x^2 - T*x + N)) (ns : ¬ IsSquare (-(π n))) :
    ∃ w : R, 4*N-T^2 = n*w^2 := by
  have irr (x : ResidueField R) : x^2 - π T*x + π N ≠ 0 := by
    obtain ⟨r,rfl⟩ := residue_surjective x
    simpa only [map_add,map_sub,map_pow,map_mul] using
      (residue_ne_zero_iff_isUnit _).mpr (good r)
  have nn : π n ≠ 0 := by
    intro e
    exact ns (by rw [e,neg_zero]; exact IsSquare.zero)
  obtain ⟨k,hk⟩ := ((residue_ne_zero_iff_isUnit _).mp nn).exists_right_inv
  have nk : ¬ IsSquare (-(π k)) := by
    intro e
    apply ns
    have i : π n * π k = 1 := by rw [← map_mul,hk,map_one]
    have h := (IsSquare.sq (π n)).mul e
    rwa [mul_neg,sq,mul_assoc,i,mul_one] at h
  let d := (4*N-T^2)*k
  have eq : π d = ((π T)^2 - 4*π N) * (-(π k)) := by
    unfold d
    rw [map_mul,map_sub,map_pow,map_mul,map_ofNat,mul_neg,← neg_mul,neg_sub]
  have nd := no_discriminant_square two irr
  have sqd : IsSquare (π d) := by
    classical
    let _ := Fintype.ofFinite (ResidueField R)
    by_contra h
    have z := quadraticChar_neg_one_iff_not_isSquare.mpr h
    rw [eq,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr nd,
      quadraticChar_neg_one_iff_not_isSquare.mpr nk] at z
    norm_num at z
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp sqd
  have nz : x ≠ 0 := by
    intro e
    have h := hx
    rw [eq,e,zero_pow (by decide : 2 ≠ 0)] at h
    exact nd (by rw [(mul_eq_zero.mp h).resolve_right (fun t => nk (t ▸ IsSquare.zero))]
                 exact IsSquare.zero)
  obtain ⟨w,hw⟩ := LocalHamilton.lift_quadratic 0 (-d) x (by simp [hx])
    (by rw [map_zero,add_zero]; exact mul_ne_zero two nz)
  have we : w^2 = d := by rwa [zero_mul,zero_add,← sub_eq_add_neg,sub_eq_zero] at hw
  exact ⟨w,by rw [we,show n*d = (4*N-T^2)*(n*k) by unfold d; ring,hk,mul_one]⟩

end
end ACSP.LocalQuaternion
