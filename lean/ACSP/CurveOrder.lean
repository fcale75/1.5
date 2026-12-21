import ACSP.CurveDegree

/-!
# Integral endomorphisms of the curve, given duality and degree

The input ring acts faithfully on geometric points, contains the
three explicit automorphisms and satisfies the elliptic curve degree
identity. Its image consists of precisely the two cosets of the
integer quaternions in the Hurwitz order.
-/
namespace ACSP.Inversion.HamiltonCurve.Omega
open scoped Classical Quaternion
noncomputable section
variable {k A : Type} [Field k] [CharP k 2] [Ring A] [StarRing A] (w : Omega k)

structure EndRing (w : Omega k) (A : Type) [Ring A] [StarRing A] where
  points : A →+* AddMonoid.End (Points k)
  faithful : Function.Injective points
  i : A
  j : A
  t : A
  left : points i = w.left.endomorphism
  right : points j = w.right.endomorphism
  rotate : points t = w.rotation
  degree : ∀ f : A, ∃ n : ℕ, f * star f = n

namespace EndRing
variable {w} (S : EndRing w A)

def basis : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1) where
  i := S.i
  j := S.j
  k := S.i * S.j
  i_mul_i := S.faithful (by simp [S.left,Shift.square])
  j_mul_j := S.faithful (by simp [S.right,Shift.square])
  i_mul_j := rfl
  j_mul_i := S.faithful (by simp [S.left,S.right,w.left.anticommute w.right w.pair])

theorem integral (x : ℍ[ℤ]) :
    S.points (S.basis.liftHom x) = w.integral x := by
  unfold Omega.integral
  rw [Trace.lift,Trace.lift]
  simp [Trace.sum,basis,Omega.basis,S.left,S.right]

include S in
theorem faithful_two {f g : A} (e : f+f = g+g) : f = g := by
  apply S.faithful
  ext P
  apply sub_eq_zero.mp
  apply two
  rw [sub_add_sub_comm]
  have h := congrArg S.points e
  rw [map_add,map_add] at h
  exact sub_eq_zero.mpr (DFunLike.congr_fun h P)

theorem rotation_sum : -S.t + -S.t = Trace.sum S.basis 1 1 1 1 := by
  apply S.faithful
  rw [map_add,map_neg,S.rotate,w.hurwitz]
  simp [Trace.sum,basis,S.left,S.right,numerator,Omega.basis]

variable [IsAlgClosed k]
include S in
theorem characteristic : CharZero A := by
  have : CharZero (AddMonoid.End (Points k)) := end_char_zero k
  constructor
  intro a b h
  have e := congrArg S.points h
  rw [map_natCast,map_natCast] at e
  exact Nat.cast_injective e

omit [IsAlgClosed k] in
private theorem half {f : A} {a b c d r : ℤ}
    (hf : f + f = Trace.sum S.basis a b c d)
    (ha : a%2 = r) (hb : b%2 = r) (hc : c%2 = r) (hd : d%2 = r) :
    f = S.basis.liftHom ⟨a/2,b/2,c/2,d/2⟩ - r • S.t := by
  apply S.faithful_two
  rw [hf,sub_add_sub_comm,← smul_add,sub_eq_add_neg,← smul_neg,neg_add,S.rotation_sum,
    Trace.lift]
  change Trace.sum S.basis a b c d =
    Trace.sum S.basis (a/2) (b/2) (c/2) (d/2) +
    Trace.sum S.basis (a/2) (b/2) (c/2) (d/2) + r • Trace.sum S.basis 1 1 1 1
  nth_rw 1 [show a = a/2+a/2+r by omega,show b = b/2+b/2+r by omega,
    show c = c/2+c/2+r by omega,show d = d/2+d/2+r by omega]
  simp only [Trace.sum,Int.cast_add,Int.cast_one,one_mul,zsmul_eq_mul,add_mul,mul_add,mul_one]
  abel

include S in
theorem image (f : AddMonoid.End (Points k)) :
    (∃ g, S.points g = f) ↔
      ∃ x : ℍ[ℤ], f = w.integral x ∨ f = w.integral x - w.rotation := by
  have : CharZero A := S.characteristic
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a,b,c,d,h,hp⟩ := Trace.coordinates S.degree S.basis g
    refine ⟨⟨a/2,b/2,c/2,d/2⟩,?_⟩
    rcases hp with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
    · left
      rw [S.half h ha hb hc hd,zero_smul,sub_zero,S.integral]
    · right
      rw [S.half h ha hb hc hd,one_smul,map_sub,S.integral,S.rotate]
  · rintro ⟨x,rfl|rfl⟩
    · exact ⟨_,S.integral x⟩
    · exact ⟨S.basis.liftHom x - S.t,by rw [map_sub,S.integral,S.rotate]⟩

end EndRing
end
end ACSP.Inversion.HamiltonCurve.Omega
