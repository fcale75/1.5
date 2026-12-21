import ACSP.CurveTrace

/-!
# Degree and the parity of the four traces
-/
namespace ACSP.Inversion.HamiltonCurve.Trace
open scoped Quaternion
noncomputable section
variable {A : Type} [Ring A] (q : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1))

theorem lift (x : ℍ[ℤ]) : q.liftHom x = sum q x.re x.imI x.imJ x.imK := by
  simp [QuaternionAlgebra.Basis.liftHom,QuaternionAlgebra.Basis.lift,sum,zsmul_eq_mul]

theorem norm [CharZero A] {f z : A} {a b c d m : ℤ}
    (e : f + z = a) (hi : q.i * z - f * q.i = b)
    (hj : q.j * z - f * q.j = c) (hk : q.k * z - f * q.k = d) (n : f*z = m) :
    a^2 + b^2 + c^2 + d^2 = 4*m := by
  let x : ℍ[ℤ] := ⟨a,b,c,d⟩
  have h : q.liftHom x = f + f := (lift q x).trans (coord q e hi hj hk).symm
  have h' : q.liftHom (star x) = z + z := by
    have t := coord q e hi hj hk
    apply add_left_cancel (a := f + f)
    rw [add_add_add_comm f f z z,e,t,lift]
    simp [x,sum]
    abel
  have g := congrArg q.liftHom (Quaternion.self_mul_star x)
  rw [map_mul,h,h',add_mul,mul_add,n] at g
  have s (y : ℤ) : q.liftHom (Quaternion.coe y) = (y:A) := by
    rw [lift]
    change sum q y 0 0 0 = _
    simp [sum]
  rw [s,Quaternion.normSq_def'] at g
  simp [x] at g
  apply Int.cast_injective (α := A)
  push_cast
  rw [← g]
  noncomm_ring

private theorem square (a : ℤ) : ∃ t : ℤ, a^2 = 4*t + a%2 := by
  refine ⟨(a/2)*(a/2+a%2),?_⟩
  nth_rw 1 [show a = 2*(a/2)+a%2 by omega]
  rcases show a%2 = 0 ∨ a%2 = 1 by omega with e | e <;> rw [e] <;> ring

theorem parity {a b c d m : ℤ} (h : a^2+b^2+c^2+d^2 = 4*m) :
    (a%2 = 0 ∧ b%2 = 0 ∧ c%2 = 0 ∧ d%2 = 0) ∨
    (a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 1) := by
  obtain ⟨i,hi⟩ := square a
  obtain ⟨j,hj⟩ := square b
  obtain ⟨k,hk⟩ := square c
  obtain ⟨l,hl⟩ := square d
  omega

end
end ACSP.Inversion.HamiltonCurve.Trace
