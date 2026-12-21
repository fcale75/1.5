import ACSP.CayleyPoint
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.LinearCombination

/-!
# Quaternion generators in a composition algebra

Use the trace and norm identities and the two alternative laws.
All products below have a specified order of evaluation.
-/
namespace ACSP.Cayley
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]

structure Composition (F O : Type) [Field F] [NonAssocRing O] [Module F O] [StarRing O] where
  re : O → F
  norm : O → F
  trace : ∀ x, x + star x = (2 * re x) • (1 : O)
  norm_eq : ∀ x, x * star x = norm x • (1 : O)
  norm_mul : ∀ x y, norm (x * y) = norm x * norm y
  scalar : ∀ (c : F) (x : O), star (c • x) = c • star x
  left : ∀ x y : O, x * (x * y) = (x * x) * y
  right : ∀ x y : O, (x * y) * y = x * (y * y)

namespace Composition
variable (C : Composition F O) {u v : O}

def pure (x : O) := x - C.re x • (1 : O)

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem pure_star (x : O) : star (C.pure x) = - C.pure x := by
  have h := C.trace x
  rw [two_mul,add_smul] at h
  rw [pure,star_sub,C.scalar,star_one,neg_sub,sub_eq_iff_eq_add]
  rw [sub_add_eq_add_sub,← h,add_sub_cancel_left]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem square (hu : star u = -u) : u * u = (-C.norm u) • (1 : O) := by
  have h := C.norm_eq u
  rw [hu,mul_neg] at h
  rw [neg_smul,← h,neg_neg]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem cross (hu : star u = -u) (hv : star v = -v) :
    u * v + v * u = (C.norm u + C.norm v - C.norm (u + v)) • (1 : O) := by
  have h := C.square (u := u + v) (by rw [star_add,hu,hv,neg_add])
  rw [add_mul,mul_add,mul_add,C.square hu,C.square hv] at h
  rw [sub_smul,add_smul,sub_eq_add_neg,← neg_smul,← h,neg_smul,neg_smul]
  abel

theorem orthogonal {c : F} (hu : star u = -u) (hv : star v = -v)
    (h : C.norm u + C.norm v - C.norm (u + v) = 2 * c * C.norm u) :
    star (v + c • u) = -(v + c • u) ∧ (v + c • u) * u = -(u * (v + c • u)) := by
  refine ⟨by rw [star_add,C.scalar,hu,hv,smul_neg,neg_add],?_⟩
  apply eq_neg_of_add_eq_zero_right
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_add_add_comm,C.cross hu hv,
    C.square hu,h,smul_smul,← add_smul,← add_smul]
  ring_nf
  exact zero_smul _ _

structure Pair (C : Composition F O) where
  i : O
  j : O
  pure_i : star i = -i
  pure_j : star j = -j
  anti : j * i = -(i * j)

namespace Pair
variable {C} (P : C.Pair)

def a := -C.norm P.i
def b := -C.norm P.j
def k := P.i * P.j

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem pure_k : star P.k = -P.k := by
  rw [k,star_mul,P.pure_i,P.pure_j,neg_mul_neg,P.anti]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem kk : P.k * P.k = -(P.a * P.b) • (1 : O) := by
  rw [C.square P.pure_k,k,C.norm_mul,a,b,neg_mul_neg]

omit [SMulCommClass F O O] in
theorem ik : P.i * P.k = P.a • P.j := by
  rw [k,C.left,C.square P.pure_i,smul_mul_assoc,one_mul]; rfl

omit [IsScalarTower F O O] in
theorem kj : P.k * P.j = P.b • P.i := by
  rw [k,C.right,C.square P.pure_j,mul_smul_comm,mul_one]; rfl

omit [IsScalarTower F O O] in
theorem ki : P.k * P.i = -(P.a • P.j) := by
  have e := C.right P.j P.i
  rw [P.anti,neg_mul,C.square P.pure_i,mul_smul_comm,mul_one] at e
  exact neg_eq_iff_eq_neg.mp e

omit [SMulCommClass F O O] in
theorem jk : P.j * P.k = -(P.b • P.i) := by
  have e := C.left P.j P.i
  rw [P.anti,mul_neg,C.square P.pure_j,smul_mul_assoc,one_mul] at e
  exact neg_eq_iff_eq_neg.mp e

end Pair

end Composition
end
end ACSP.Cayley
