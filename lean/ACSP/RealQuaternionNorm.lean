import ACSP.PositiveLevel
import ACSP.IsometryPaths

/-! # The positive quadratic form of a definite real quaternion algebra -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel TwoCharts Module Topology
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    (B : QuaternionModel ℝ D)
    (ha : B.a < 0) (hb : B.b < 0)

def norm (x : D) := (B.vector.symm (x * star x)) 0

theorem norm_eq (x : D) : norm B x = (B.equiv x * star (B.equiv x)).re := by
  change (B.equiv (x * star x)).re = _
  rw [map_mul,B.conj]

theorem norm_scalar (x : D) : algebraMap ℝ D (norm B x) = x * star x := by
  apply B.equiv.injective
  rw [B.equiv.commutes,map_mul,B.conj,norm_eq]
  exact (QuaternionAlgebra.mul_star_eq_coe _).symm

theorem norm_continuous [FiniteDimensional ℝ D] [ContinuousStar D] : Continuous (norm B) :=
  (continuous_apply 0).comp
    (B.vector.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.mul continuous_id.star))

theorem norm_scale (t : ℝ) (x : D) : norm B (t • x) = t^2 * norm B x := by
  unfold norm
  have h : star (t • x) = t • star x := by
    rw [Algebra.smul_def,star_mul,B.star_scalar,Algebra.smul_def,Algebra.commutes]
  rw [h,smul_mul_assoc,mul_smul_comm,smul_smul,← sq,map_smul]
  rfl

theorem norm_zero : norm B 0 = 0 := by simp [norm]

include ha hb in
theorem norm_positive (x : D) (ne : x ≠ 0) : 0 < norm B x := by
  have form : norm B x = (B.equiv x).re^2 + (-B.a) * (B.equiv x).imI^2 +
      (-B.b) * (B.equiv x).imJ^2 + (-B.a) * (-B.b) * (B.equiv x).imK^2 := by
    rw [norm_eq]
    simp only [QuaternionAlgebra.re_mul,QuaternionAlgebra.re_star,QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star,QuaternionAlgebra.imK_star]
    ring
  rw [form]
  have a := neg_pos.mpr ha
  have b := neg_pos.mpr hb
  by_cases h : (B.equiv x).re = 0
  · by_cases i : (B.equiv x).imI = 0
    · by_cases j : (B.equiv x).imJ = 0
      · have k : (B.equiv x).imK ≠ 0 := by
          intro k
          apply ne
          apply B.equiv.injective
          rw [map_zero]
          exact QuaternionAlgebra.ext h i j k
        positivity
      positivity
    positivity
  positivity

include ha hb in
theorem norm_nonnegative (x : D) : 0 ≤ norm B x := by
  by_cases e : x = 0
  · rw [e,norm_zero]
  exact (norm_positive B ha hb x e).le

include B in
theorem dimension : finrank ℝ D = 4 := by
  rw [← B.vector.finrank_eq,finrank_pi_fintype]
  simp

end
end ACSP.Arithmetic.RealIsometries
