import ACSP.CurveNorm
/-!
# Consequences of the elliptic curve degree identity

In a ring with adjoint satisfying f f* = [deg f], a square root of
-1 has degree one. Polarizing the degree identity computes all four
integer coordinates of 2f.
-/
namespace ACSP.Inversion.HamiltonCurve.Trace
open scoped Quaternion
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [CharZero A]
    (degree : ∀ f : A, ∃ n : ℕ, f * star f = n)
    (q : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1))

include degree in
theorem conjugate {f : A} (sq : f*f = -1) : star f = -f := by
  obtain ⟨m,h⟩ := degree f
  have s : (m:A) * m = 1 := by
    calc
      _ = f * (m:A) * star f := by rw [(Nat.commute_cast f m).eq,mul_assoc,h]
      _ = f * f * star (f*f) := by rw [← h,star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [sq]; simp
  have em : m = 1 := by
    have : m*m = 1 := Nat.cast_injective (R := A) (by rw [Nat.cast_mul,Nat.cast_one,s])
    exact Nat.eq_one_of_mul_eq_one_left this
  rw [em,Nat.cast_one] at h
  calc
    _ = -(f*f) * star f := by rw [sq,neg_neg,one_mul]
    _ = -f := by rw [neg_mul,mul_assoc,h,mul_one]

omit [CharZero A] in
include degree in
theorem pair (f g : A) : ∃ n : ℤ, f * star g + g * star f = n := by
  obtain ⟨u,hu⟩ := degree f
  obtain ⟨v,hv⟩ := degree g
  obtain ⟨m,hm⟩ := degree (f+g)
  refine ⟨(m:ℤ)-u-v,?_⟩
  rw [star_add,add_mul,mul_add,mul_add] at hm
  push_cast
  rw [← hm,← hu,← hv]
  abel

include degree in
theorem imaginary (f g : A) (sq : g*g = -1) : ∃ n : ℤ, g * star f - f * g = n := by
  obtain ⟨n,h⟩ := pair degree g f
  rw [conjugate degree sq,mul_neg,← sub_eq_add_neg] at h
  exact ⟨n,h⟩

include degree in
theorem coordinates (f : A) :
    ∃ a b c d : ℤ, f + f = sum q a b c d ∧
      ((a%2 = 0 ∧ b%2 = 0 ∧ c%2 = 0 ∧ d%2 = 0) ∨
       (a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 1)) := by
  obtain ⟨a,e⟩ := pair degree f 1
  rw [star_one,mul_one,one_mul] at e
  obtain ⟨b,hi⟩ := imaginary degree f q.i (by simp)
  obtain ⟨c,hj⟩ := imaginary degree f q.j (by simp)
  obtain ⟨d,hk⟩ := imaginary degree f q.k (by simp)
  obtain ⟨m,hm⟩ := degree f
  exact ⟨a,b,c,d,coord q e hi hj hk,parity (norm q e hi hj hk
    (m := (m:ℤ)) (by simpa using hm))⟩

end
end ACSP.Inversion.HamiltonCurve.Trace
