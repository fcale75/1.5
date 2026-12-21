import ACSP.PlaneTrace

/-!
# The three multiplication rules in the orthogonal complement

Polarize the two alternative laws. The first mixed product follows
by polarizing on the right, the other by conjugation. Polarizing
on the left then gives the product of two normal vectors.
-/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [Nontrivial O] (C : Composition F O)

include C in
omit [CharZero F] [Nontrivial O] in
theorem right_cross (x y z : O) :
    x*y*z + x*z*y = x*(y*z) + x*(z*y) := by
  have h := C.right x (y+z)
  simp only [add_mul,mul_add,C.right x y,C.right x z] at h
  rw [add_add_add_comm,add_add_add_comm (x*(y*y)) (x*(z*y))] at h
  apply add_left_cancel (a := x*(y*y) + x*(z*z))
  calc
    _ = x*(y*y) + x*y*z + (x*z*y + x*(z*z)) := by abel
    _ = _ := by rw [h]; abel

include C in
omit [CharZero F] [Nontrivial O] in
theorem left_cross (x y z : O) :
    x*(y*z) + y*(x*z) = (x*y)*z + (y*x)*z := by
  have h := C.left (x+y) z
  simp only [add_mul,mul_add,C.left x z,C.left y z] at h
  apply add_left_cancel (a := (x*x)*z + (y*y)*z)
  calc
    _ = (x*x)*z + y*(x*z) + (x*(y*z) + (y*y)*z) := by abel
    _ = _ := by rw [h]; abel

namespace Pair
variable {C} (P : C.Pair)
local notation "Q" => ℍ[F,P.a,P.b]
variable [IsScalarTower F O O] [SMulCommClass F O O] {z : O}

theorem exchange (hz : z ∈ P.pairing.ker) (x : Q) :
    z * P.map x = P.map (star x) * z := by
  have h := (C.pure_iff _).mp (P.zero_pair hz x)
  rw [star_mul,P.pure_normal hz,mul_neg,neg_inj,← P.conjugation] at h
  exact h.symm

theorem pure_product (hz : z ∈ P.pairing.ker) (x : Q) :
    star (P.map x * z) = -(P.map x * z) := by
  rw [star_mul,P.pure_normal hz,neg_mul,← P.conjugation,P.exchange hz,star_star]

theorem mixed_right (hz : z ∈ P.pairing.ker) (x y : Q) :
    P.map x * z * P.map y = P.map (x * star y) * z := by
  have h := C.right_cross (P.map x) (P.map y) z
  rw [← mul_add,P.exchange hz,← add_mul,← map_add,QuaternionAlgebra.self_add_star',
    P.scalar,smul_mul_assoc,one_mul,mul_smul_comm] at h
  apply add_left_cancel (a := P.map x * P.map y * z)
  rw [h,← P.product,← add_mul,← map_add,← mul_add,QuaternionAlgebra.self_add_star',
    P.product,P.scalar,mul_smul_comm,mul_one,smul_mul_assoc]

theorem mixed_left (hz : z ∈ P.pairing.ker) (x y : Q) :
    P.map x * (P.map y * z) = P.map (y*x) * z := by
  have h := congrArg star (P.mixed_right hz y (star x))
  rw [star_mul,← P.conjugation,star_star,P.pure_product hz,P.pure_product hz,
    mul_neg,neg_inj] at h
  exact h

theorem normal_square (hz : z ∈ P.pairing.ker) (x : Q) :
    P.map x * z * z = (-C.norm z) • P.map x := by
  rw [C.right,C.square (P.pure_normal hz),mul_smul_comm,mul_one]

theorem normal_product (hz : z ∈ P.pairing.ker) (x y : Q) :
    P.map x * z * (P.map y * z) = (-C.norm z) • P.map (star y * x) := by
  have h := C.left_cross (P.map x * z) (P.map y) z
  rw [P.normal_square hz,mul_smul_comm,← P.product,P.mixed_right hz,P.mixed_left hz,
    P.normal_square hz,P.normal_square hz] at h
  apply add_right_cancel (b := (-C.norm z) • P.map (y*x))
  rw [h,← smul_add,← smul_add,← map_add,← map_add,← mul_add,← add_mul,add_comm (star y),
    QuaternionAlgebra.self_add_star',P.product,P.product,P.scalar,mul_smul_comm,
    smul_mul_assoc,mul_one,one_mul]

end Pair
end
end ACSP.Cayley.Composition
