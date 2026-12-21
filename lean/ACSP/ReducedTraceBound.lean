import ACSP.SmallQuadratic
import ACSP.RationalNorm
import ACSP.DiagonalForm

/-!
# The trace inequality in a quaternion division algebra

If the norm of the trace were too large, the reduced characteristic
polynomial would split over the ground field. Then the element is scalar.
-/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section

variable {K D : Type} [NormedField K] [DivisionRing D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D)
local notation "ι" => algebraMap K D

theorem nrd_field (a : K) : B.nrd (ι a) = a^2 := by
  apply (algebraMap K D).injective
  rw [nrd_scalar,B.star_scalar,sq,map_mul]

theorem nrd_eq_zero (x : D) : B.nrd x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra ne
    exact B.nrd_ne_zero (Units.mk0 x ne) h
  · rintro rfl
    simp [nrd]

theorem nrd_shift (x : D) {t : K} (ht : ι t = x + star x) (z : K) :
    B.nrd (x - ι z) = B.nrd x - z * (t-z) := by
  apply (algebraMap K D).injective
  rw [nrd_scalar,map_sub,map_mul,map_sub,nrd_scalar,ht,star_sub,B.star_scalar,
    sub_mul,mul_sub,mul_sub,mul_sub,mul_add,Algebra.commutes z x]
  abel

variable [CompleteSpace K] [IsUltrametricDist K]

theorem trace_le (x : D) {t : K} (ht : ι t = x + star x) :
    ‖t‖ ^ 2 ≤ ‖B.nrd x‖ := by
  by_contra! h
  obtain ⟨z,hz⟩ := OddDivision.large_trace h
  have e : x = ι z := by
    apply sub_eq_zero.mp
    rw [← B.nrd_eq_zero,B.nrd_shift x ht,hz,sub_self]
  rw [e,B.star_scalar,← map_add] at ht
  have eq := (algebraMap K D).injective ht
  rw [eq,e,B.nrd_field,norm_pow] at h
  have le := IsUltrametricDist.norm_add_le_max z z
  rw [max_self] at le
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).not_gt h

variable [CharZero K]

theorem nrd_one_add (x : D) (h : ‖B.nrd x‖ ≤ 1) : ‖B.nrd (1+x)‖ ≤ 1 := by
  obtain ⟨t,ht⟩ := B.fixed (x := x + star x) (by simp [add_comm])
  have bound : ‖t‖ ≤ 1 := by
    have le := (B.trace_le x ht).trans h
    nlinarith
  have e : B.nrd (1+x) = 1 + t + B.nrd x := by
    apply (algebraMap K D).injective
    rw [nrd_scalar,map_add,map_add,map_one,ht,nrd_scalar,star_add,star_one,add_mul,
      one_mul,mul_add,mul_one]
    abel
  rw [e]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  exact max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le bound)) h

end
end ACSP.Hermitian.QuaternionModel
