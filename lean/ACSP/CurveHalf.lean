import ACSP.CurveRotation
import ACSP.CurveRational
/-!
# The half-integral Hurwitz generator

Writing T for rotation, T² + T + 1 = 0 applied to iP gives
(j-k)TP = (k-i)P. Multiply by k-j. Since multiplication by
two is injective, the resulting identity also gives additivity.
-/
namespace ACSP.Inversion.HamiltonCurve.Omega
open Hermitian.QuaternionModel.Hamilton
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (w : Omega k)

theorem relation (P : Points k) :
    (w.basis.j - w.basis.k) (w.rot P) = (w.basis.k - w.basis.i) P := by
  have e := w.orbit (w.left.move P)
  rw [w.cycle_i,w.cycle_j] at e
  change w.basis.i P + w.basis.j (w.rot P) = -(w.basis.k (w.rot (w.rot P))) at e
  rw [← map_neg,← w.orbit,map_add] at e
  change w.basis.j (w.rot P) - w.basis.k (w.rot P) = w.basis.k P - w.basis.i P
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (w.basis.i P)]; exact e)

def numerator : AddMonoid.End (Points k) := 1 + w.basis.i + w.basis.j + w.basis.k

theorem twice_rotation (P : Points k) :
    w.rot P + w.rot P = -w.numerator P := by
  have L : (w.basis.k - w.basis.j) * (w.basis.j - w.basis.k) = 1 + 1 := by
    simp [sub_mul,mul_sub,w.basis.k_mul_j,w.basis.j_mul_j,w.basis.k_mul_k,w.basis.j_mul_k]
    abel
  have R : (w.basis.k - w.basis.j) * (w.basis.k - w.basis.i) = -w.numerator := by
    simp [sub_mul,mul_sub,w.basis.k_mul_k,w.basis.j_mul_k,w.basis.k_mul_i,w.basis.j_mul_i,
      numerator]
    abel
  have e := congrArg (w.basis.k - w.basis.j) (w.relation P)
  change ((w.basis.k - w.basis.j) * (w.basis.j - w.basis.k)) (w.rot P) =
    ((w.basis.k - w.basis.j) * (w.basis.k - w.basis.i)) P at e
  rw [L,R] at e
  exact e

def rotation : AddMonoid.End (Points k) where
  toFun := w.rot
  map_zero' := rfl
  map_add' P Q := by
    apply sub_eq_zero.mp
    apply two
    rw [sub_add_sub_comm,w.twice_rotation,add_add_add_comm (w.rot P) (w.rot Q),
      w.twice_rotation,w.twice_rotation,map_add,neg_add,sub_self]

theorem hurwitz : (-w.rotation) + (-w.rotation) = w.numerator := by
  ext P
  change -w.rot P + -w.rot P = _
  rw [← neg_add,w.twice_rotation,neg_neg]

end
end ACSP.Inversion.HamiltonCurve.Omega
