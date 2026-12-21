import ACSP.DivisionNorm
import ACSP.ReversingScalars

/-! # Norms on a quadratic plane and its orthogonal complement -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

variable {L D : Type} [NormedField L] [DivisionRing D] [StarRing D] [Algebra L D]
    (B : QuaternionModel L D)
local notation "ι" => algebraMap L D

theorem plane_norm {u : D} {T : L} (tr : ι T = u + star u) (x y : L) :
    B.nrd (y • u - ι x) = x^2 - T*x*y + B.nrd u*y^2 := by
  have h : ι (y*T) = y • u + star (y • u) := by
    rw [Algebra.smul_def,map_mul,tr,star_mul,B.star_scalar,mul_add,Algebra.commutes y (star u)]
  rw [B.nrd_shift _ h,Algebra.smul_def,B.nrd_mul,B.nrd_field]
  ring

theorem nrd_star (x : D) : B.nrd (star x) = B.nrd x := by
  apply (algebraMap L D).injective
  rw [B.nrd_scalar,B.nrd_scalar,star_star,(B.comm x).eq]

theorem nrd_neg (x : D) : B.nrd (-x) = B.nrd x := by
  apply (algebraMap L D).injective
  rw [B.nrd_scalar,B.nrd_scalar,star_neg,neg_mul_neg]

theorem nrd_orthogonal {p w : D} (pure : star p = -p) (perp : p*w = star w*p) :
    B.nrd (w+p) = B.nrd w + B.nrd p := by
  apply (algebraMap L D).injective
  rw [map_add,B.nrd_scalar,B.nrd_scalar,B.nrd_scalar,(B.comm (w+p)).eq,
    (B.comm w).eq,(B.comm p).eq,star_add,add_mul,mul_add,mul_add,← perp,pure,neg_mul]
  abel

include B in
theorem plane_perp {p u : D} (h : p*u = star u*p) (x y : L) :
    p*(y • u - ι x) = star (y • u - ι x)*p := by
  rw [mul_sub,star_sub,sub_mul,B.star_scalar,Algebra.commutes x p,mul_smul_comm,h,
    Algebra.smul_def,Algebra.smul_def,star_mul,B.star_scalar,← mul_assoc,
    Algebra.commutes y (star u)]

set_option maxHeartbeats 500000 in
theorem missing_value [CharZero L] {p u : D} (np : p ≠ 0)
    (pure : star p = -p) (perp : p*u = star u*p) (x y : L) :
    B.nrd (y • u - ι x) ≠ -B.nrd p := by
  intro h
  let w := y • u - ι x
  have z : B.nrd (w+p) = 0 := by unfold w; rw [nrd_orthogonal B pure (plane_perp B perp x y),h,neg_add_cancel]
  have eq := eq_neg_of_add_eq_zero_left ((B.nrd_eq_zero _).mp z)
  change B.nrd w = _ at h
  rw [eq,nrd_neg] at h
  exact np ((B.nrd_eq_zero _).mp (by linear_combination h / 2))

end
end ACSP.LocalQuaternion

