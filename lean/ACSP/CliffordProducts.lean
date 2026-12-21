import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Four vectors in a binary Clifford algebra -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
noncomputable section
variable {F R : Type} [Field F] [Ring R] [Algebra F R]
    {E Z : R} {k c : F}

theorem combination_square (e : E * E = k • (1 : R)) (z : Z * Z = (k*c) • (1 : R))
    (orth : E * Z = -(Z * E)) (x y : F) :
    (x • E + y • Z) * (x • E + y • Z) = (k*(x^2 + c*y^2)) • (1 : R) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,e,z,orth]
  module

theorem triple_product (e : E * E = k • (1 : R)) (z : Z * Z = (k*c) • (1 : R))
    (orth : E * Z = -(Z * E)) (x y : F) :
    (x • E + Z) * E * (y • E + Z) =
      k • ((x*y-c) • E + (x+y) • Z) := by
  have ze : Z * E = -(E * Z) := by rw [orth,neg_neg]
  have a : (Z * E) * E = k • Z := by rw [mul_assoc,e,mul_smul_comm,mul_one]
  have b : (Z * E) * Z = -((k*c) • E) := by
    rw [ze,neg_mul,mul_assoc,z,mul_smul_comm,mul_one]
  rw [add_mul,smul_mul_assoc,e,add_mul,mul_add,mul_add,mul_smul_comm y (Z*E),a,b]
  simp only [smul_mul_assoc,one_mul]
  module

theorem four_product (e : E * E = k • (1 : R)) (z : Z * Z = (k*c) • (1 : R))
    (orth : E * Z = -(Z * E)) (x y : F) :
    (x • E + Z) * E * (y • E + Z) * ((x*y-c) • E + (x+y) • Z) =
      (k^2 * (x^2+c) * (y^2+c)) • (1 : R) := by
  rw [triple_product e z orth,smul_mul_assoc,combination_square e z orth,smul_smul]
  congr 1
  ring

end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
