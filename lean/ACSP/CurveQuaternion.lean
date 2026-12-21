import ACSP.CurveShift
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The integral Hamilton action on y² + y = x³

Choose ω²+ω=1. Use (a,b)=(1,ω) for i and (ω,ω) for j.
Their squares change y to y+1, as does exchanging their order.
This is negation on the elliptic curve.
-/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

theorem Shift.square (u : Shift k) : u.endomorphism * u.endomorphism = -1 := by
  ext P
  change u.move (u.move P) = -P
  cases P with
  | zero => exact (neg_zero : -(0 : Points k) = 0).symm
  | some x y h =>
    simp only [move,Affine.Point.neg_some,Affine.Point.some.injEq,negative,ordinate]
    grind [cube]

theorem Shift.anticommute (u v : Shift k) (pair : u.a^2*v.a + v.a^2*u.a = 1) :
    v.endomorphism * u.endomorphism = -(u.endomorphism * v.endomorphism) := by
  ext P
  change v.move (u.move P) = -u.move (v.move P)
  cases P with
  | zero => exact (neg_zero : -(0 : Points k) = 0).symm
  | some x y h =>
    simp only [move,Affine.Point.neg_some,Affine.Point.some.injEq,negative,ordinate]
    grind

structure Omega (k : Type) [Field k] where
  val : k
  trace : val^2 + val = 1

theorem has_omega (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Nonempty (Omega k) := by
  let f : k[X] := X^2 + X + 1
  have deg : f.degree = 2 := by unfold f; compute_degree!
  have nz : f.degree ≠ 0 := by rw [deg]; norm_num
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f nz
  simp [f,IsRoot.def] at ha
  exact ⟨⟨a,by grind⟩⟩

namespace Omega
variable (w : Omega k)

def left : Shift k := ⟨1,w.val,one_pow 3,w.trace⟩
def right : Shift k := ⟨w.val,w.val,by grind [trace],w.trace⟩

theorem pair : w.left.a^2*w.right.a + w.right.a^2*w.left.a = 1 := by
  simpa [left,right,add_comm] using w.trace

def basis : QuaternionAlgebra.Basis (AddMonoid.End (Points k)) (-1:ℤ) 0 (-1) where
  i := w.left.endomorphism
  j := w.right.endomorphism
  k := w.left.endomorphism * w.right.endomorphism
  i_mul_i := by simp [Shift.square]
  j_mul_j := by simp [Shift.square]
  i_mul_j := rfl
  j_mul_i := by simpa using w.left.anticommute w.right w.pair

def integral : ℍ[ℤ] →ₐ[ℤ] AddMonoid.End (Points k) := w.basis.liftHom

end Omega
end
end ACSP.Inversion.HamiltonCurve
