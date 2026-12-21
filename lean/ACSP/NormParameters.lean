import ACSP.NormApproximation

/-!
# Two parameters for norm one

For a unit y put r(y) = star(y) y⁻¹. A norm-one element u is
r(1 + star(u)) whenever that denominator is invertible. Otherwise
use -u, since the norms of 1 + star(u) and 1 - star(u) sum to 4.
A skew unit represents -1. Thus two parameters work simultaneously
at any finite set of places, even if different signs are needed.
-/
namespace ACSP.Hermitian
open Filter Topology

variable {A : Type*} [Ring A] [StarRing A]

noncomputable def ratio (y : A) := star y * Ring.inverse y

theorem ratio_eq {y u : A} (unit : IsUnit y) (e : star y = u*y) : ratio y = u := by
  rw [ratio,e,mul_assoc,Ring.mul_inverse_cancel _ unit,mul_one]

theorem ratio_plus {u : A} (norm : u * star u = 1) (unit : IsUnit (1 + star u)) :
    ratio (1 + star u) = u := by
  apply ratio_eq unit
  rw [star_add,star_one,star_star,mul_add,mul_one,norm,add_comm]

theorem parameters [CharZero A] (comm : ∀ x : A, Commute x (star x))
    (scalar : ∀ x : A, x * star x ≠ 0 → IsUnit (x * star x))
    {z : A} (unit : IsUnit z) (skew : star z = -z) {u : A} (norm : u * star u = 1) :
    ∃ y w : A, IsUnit y ∧ IsUnit w ∧ ratio y * ratio w = u := by
  have get (x : A) (nx : x * star x ≠ 0) : IsUnit x :=
    ((comm x).isUnit_mul_iff.mp (scalar x nx)).1
  by_cases plus : (1 + star u) * star (1 + star u) = 0
  · have alt : (1 + star (-u)) * star (1 + star (-u)) ≠ 0 := by
      have sum : (1 + star u) * star (1 + star u) +
          (1 + star (-u)) * star (1 + star (-u)) = 4 := by
        have hu : star u * u = 1 := (comm u).eq.symm.trans norm
        simp only [star_neg,star_add,star_star,star_one,mul_add,add_mul,mul_one,one_mul,
          neg_mul,mul_neg,hu]
        rw [show (4:A) = 1+1+1+1 by norm_num]
        abel
      rw [plus,zero_add] at sum
      rw [sum]
      norm_num
    have un := get _ alt
    have neg : ratio z = -1 := ratio_eq unit (by rwa [neg_one_mul])
    exact ⟨_,z,un,unit,by rw [neg,ratio_plus (by rw [star_neg,neg_mul_neg,norm]) un,
      mul_neg_one,neg_neg]⟩
  have un := get _ plus
  exact ⟨_,1,un,isUnit_one,by rw [ratio_plus norm un]; simp [ratio]⟩

variable {D : Type*} [DivisionRing D] [StarRing D]

theorem rational_norm (comm : ∀ x : D, Commute x (star x)) {d : D} (hd : d ≠ 0) :
    (star d * d⁻¹) * star (star d * d⁻¹) = 1 := by
  rw [star_mul,star_star,star_inv₀,← mul_assoc,
    mul_assoc (star d),((comm d).inv_left₀.inv_right₀).eq,
    ← mul_assoc,mul_inv_cancel₀ (star_ne_zero.mpr hd),one_mul,inv_mul_cancel₀ hd]

theorem sign_unit (st : ∀ x : D, Commute x (star x)) {d b : D} (hd : d ≠ 0) (hb : b ≠ 0) :
    let r := star d * d⁻¹ * (star b * b⁻¹)
    r * star r = 1 := by
  dsimp only
  rw [star_mul _ (star b * b⁻¹),← mul_assoc,mul_assoc _ (star b * b⁻¹),
    rational_norm st hb,mul_one,rational_norm st hd]

theorem mapped_ratio (f : D →+* A) (st : ∀ x, f (star x) = star (f x)) {d : D} (nd : d ≠ 0) :
    f (star d * d⁻¹) = ratio (f d) := by
  symm
  apply ratio_eq (IsUnit.map f (isUnit_iff_ne_zero.mpr nd))
  rw [← st,← map_mul,mul_assoc,inv_mul_cancel₀ nd,mul_one]

end ACSP.Hermitian
