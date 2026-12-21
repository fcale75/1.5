import ACSP.CurveHalf
/-!
# Trace coordinates without an endomorphism classification

Let f have adjoint z. If the four traces against 1,i,j,k are
scalar, the relations with i and j determine the commutator with k,
while the trace against k determines the anticommutator.
-/
namespace ACSP.Inversion.HamiltonCurve
open scoped Quaternion
noncomputable section
namespace Trace
variable {A : Type} [Ring A] (q : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1))

def sum (a b c d : ℤ) : A := (a:A) + b * q.i + c * q.j + d * q.k

theorem coord {f z : A} {a b c d : ℤ}
    (e : f + z = a) (hi : q.i * z - f * q.i = b)
    (hj : q.j * z - f * q.j = c) (hk : q.k * z - f * q.k = d) :
    f + f = sum q a b c d := by
  have ez : z = (a:A) - f := by rw [← e]; abel
  rw [ez,mul_sub] at hi hj hk
  have i : f * q.i = q.i * (a:A) - q.i * f - b := by rw [← hi]; abel
  have j : f * q.j = q.j * (a:A) - q.j * f - c := by rw [← hj]; abel
  have k : f * q.k = -(b:A) * q.j + c * q.i + q.k * f := by
    rw [← q.i_mul_j,← mul_assoc,i,sub_mul,sub_mul,mul_assoc q.i f,j,
      mul_sub,mul_sub,← mul_assoc q.i q.j,← mul_assoc q.i q.j,mul_assoc q.i (a:A),Int.cast_commute a q.j |>.eq,
      ← mul_assoc q.i q.j,Int.commute_cast q.i c |>.eq]
    rw [neg_mul]
    abel
  rw [k,neg_mul] at hk
  have h : q.k * (f+f) = q.k * sum q a b c d := by
    rw [sum,mul_add,mul_add,mul_add,mul_add,← mul_assoc q.k (b:A),← mul_assoc q.k (c:A),
      ← mul_assoc q.k (d:A),Int.commute_cast q.k b |>.eq,Int.commute_cast q.k c |>.eq,
      Int.commute_cast q.k d |>.eq,mul_assoc,mul_assoc,mul_assoc,q.k_mul_i,q.k_mul_j,q.k_mul_k]
    simp
    rw [← hk]
    abel
  have t := congrArg (fun x => q.k * x) h
  have kk : q.k * q.k = -1 := by simp
  simpa only [← mul_assoc,kk,neg_one_mul,neg_inj] using t

end Trace
end
end ACSP.Inversion.HamiltonCurve
