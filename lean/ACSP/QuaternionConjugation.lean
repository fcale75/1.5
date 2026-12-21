import ACSP.QuaternionPurePair
import ACSP.DiagonalForm

/-! # Algebra isomorphisms preserve quaternionic conjugation

The discrepancy t between the two conjugates of z is scalar by the
trace identity. The norm identity makes zt scalar too. -/
namespace ACSP.Hermitian
open Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
local notation "ι" => algebraMap F D

namespace ScalarFixed
variable (fix : ScalarFixed F D) {a b : F} (e : D ≃ₐ[F] ℍ[F,a,b])

include fix in
omit [CharZero F] in
theorem image_scalar {x : D} (h : star x = x) : star (e x) = e x := by
  obtain ⟨r,rfl⟩ := (fix _).mp h
  rw [e.commutes]
  exact star_coe _

include fix in
theorem conjugation (x : D) : e (star x) = star (e x) := by
  let z := e x
  let t := e (star x) - star z
  have ht : star t = t := by
    have h := fix.image_scalar e (x := x + star x) (by rw [star_add,star_star,add_comm])
    rw [map_add,star_add] at h
    unfold t z
    rw [star_sub,star_star,sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans (h.trans (add_comm _ _))
  have hzt : star (z*t) = z*t := by
    have h := fix.image_scalar e (x := x * star x) (by rw [star_mul,star_star])
    rw [map_mul] at h
    unfold t z
    rw [mul_sub,star_sub,h,star_mul (e x) (star (e x)),star_star]
  by_cases zero : t = 0
  · exact sub_eq_zero.mp zero
  have fixed : star z = z := by
    have : NoZeroDivisors ℍ[F,a,b] :=
      e.symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
    rw [star_mul,ht,show t * star z = star z * t by
      rw [QuaternionAlgebra.star_eq_self.mp ht]; exact Algebra.commutes (A := ℍ[F,a,b]) t.re (star z)] at hzt
    exact mul_right_cancel₀ zero hzt
  have eq : star x = x := by
    apply (fix x).mpr
    refine ⟨z.re,e.injective ?_⟩
    rw [e.commutes]
    exact (QuaternionAlgebra.star_eq_self.mp fixed).symm
  exact (congrArg e eq).trans fixed.symm

def model (fix : ScalarFixed F D) (e : D ≃ₐ[F] ℍ[F,a,b]) : QuaternionModel F D :=
  ⟨a,b,e,fix.conjugation e⟩

include fix in
theorem exists_model (dim : finrank F D = 4) : Nonempty (QuaternionModel F D) := by
  obtain ⟨_,_,⟨f⟩⟩ := fix.presentation dim
  exact ⟨fix.model f⟩

end ScalarFixed

theorem QuaternionModel.scalarFixed (B : QuaternionModel F D) : ScalarFixed F D := by
  intro x
  refine ⟨B.fixed,?_⟩
  rintro ⟨r,rfl⟩
  exact B.star_scalar r

end
end ACSP.Hermitian
