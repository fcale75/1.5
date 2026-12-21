import ACSP.PeriodMatrices

/-! # Matrix form of horizontality for monodromy

The comparison columns are killed by the sum of the monodromies
on the filtered module and on the coefficients. -/
namespace ACSP.TwoLines.Period
open Matrix
open scoped Matrix
noncomputable section
variable {L R : Type} [Field L] [CommRing R] [Algebra L R]
    (d : R →ₗ[L] R) (N : Two L) (p : Two R)

theorem diff_product (i j : Fin 2) :
    d ((extend R N * p) i j) = (extend R N * (p.map d)) i j := by
  simp only [Matrix.mul_apply,map_sum,extend_apply,Matrix.map_apply,
    ← Algebra.smul_def,map_smul]

theorem horizontal_translation (f : R →ₐ[L] R)
    (linear : ∀ x : R, d (d x) = 0 → f x = x + d x)
    (nil : N * N = 0)
    (h : ∀ i j, d (p i j) = -(extend R N * p) i j) :
    p = extend R (1 + N) * send f p := by
  have nh : p.map d = -(extend R N * p) := Matrix.ext h
  have z : extend R N * p.map d = 0 := by
    rw [nh,mul_neg,← Matrix.mul_assoc,← map_mul,nil,map_zero,zero_mul,neg_zero]
  have e : send f p = p - extend R N * p := by
    ext i j
    have zz : d (d (p i j)) = 0 := by
      rw [h,map_neg,diff_product,z,Matrix.zero_apply,neg_zero]
    rw [send_apply,linear _ zz,h,Matrix.sub_apply,sub_eq_add_neg]
  rw [e,map_add,map_one,Matrix.add_mul,one_mul,Matrix.mul_sub,
    ← Matrix.mul_assoc,← map_mul,nil,map_zero,zero_mul,sub_zero,sub_add_cancel]

end
end ACSP.TwoLines.Period
