import ACSP.ThreeAxis

/-! # Rescaling the second generator by a quadratic norm -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open QuadraticForms QuaternionModel
open scoped Quaternion
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero F] (B : QuaternionModel F D)
local notation "ι" => algebraMap F D

include B in
theorem second_axis {i j : D} {d : F} (nd : d ≠ 0)
    (hi : i*i = ι (-3)) (hj : j*j = ι (-d)) (anti : j*i = -(i*j))
    (ratio : EisensteinNorm (2/d)) : Hamilton F D := by
  obtain ⟨x,y,e⟩ := ratio
  let u := ι x + y • i
  let w := ι x - y • i
  have commute : u*i = i*u := by
    unfold u
    rw [add_mul,mul_add,Algebra.commutes x i,
      smul_mul_assoc,mul_smul_comm]
  have twist : j*u = w*j := by
    unfold u w
    rw [mul_add,sub_mul,Algebra.commutes x j,mul_smul_comm,smul_mul_assoc,anti,smul_neg,
      sub_eq_add_neg]
  have prod : u*w = ι (2/d) := by
    unfold u w
    rw [← e,add_mul,mul_sub,mul_sub,Algebra.commutes x (y • i),
      show y • i * y • i = ι (y^2 * -3) by
        rw [smul_mul_assoc,mul_smul_comm,hi,smul_smul,Algebra.smul_def,pow_two,map_mul,map_mul,map_mul],
      ← map_mul]
    simp only [sub_eq_add_neg]
    rw [show x^2 + 3*y^2 = x*x + -(y^2 * -3) by ring,map_add,map_neg]
    abel
  have sq : u*j*(u*j) = ι (-2) := by
    rw [← mul_assoc (u*j),mul_assoc u,twist,← mul_assoc,prod,mul_assoc,hj,← map_mul,
      mul_neg,div_mul_cancel₀ _ nd]
  have a : u*j*i = -(i*(u*j)) := by
    rw [mul_assoc,anti,mul_neg,← mul_assoc,commute,mul_assoc]
  have dim : finrank F D = 4 := by rw [← B.vector.finrank_eq]; simp
  obtain ⟨h⟩ := presentation (by norm_num : (-3:F) ≠ 0) (by norm_num : (-2:F) ≠ 0) dim hi sq a
  exact ⟨h.symm.trans (hamilton_change F).some⟩

end
end ACSP.LocalQuaternion

