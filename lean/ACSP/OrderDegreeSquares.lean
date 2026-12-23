import ACSP.OrderScalarIntegers

/-! # A quaternion with square degrees for every scalar translate

Conjugate a pure quaternion to its negative inside the rational algebra.
Clearing denominators makes this conjugacy available in the order.
For large n the degree of n plus a nonzero pure quaternion lies
strictly between two consecutive squares.
-/
namespace ACSP.Hermitian.Orders
open Module
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
set_option maxHeartbeats 2000000

variable (δ : S → ℤ) (comp : ∀ a b : S, δ (a*b) = δ a * δ b)
    (scalar : ∀ n : ℤ, δ (n : S) = n^2)

include B ord comp scalar in
theorem degree_ne_zero {x : S} (ne : x ≠ 0) : δ x ≠ 0 := by
  obtain ⟨n,hn⟩ := fixed_integer B S ord (x := x * star x) (by rw [star_mul,star_star])
  have nz : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hn
    exact mul_ne_zero ne (star_ne_zero.mpr ne) hn
  intro e
  have h := comp x (star x)
  rw [hn,scalar,e,zero_mul] at h
  exact pow_ne_zero 2 nz h

theorem square_gap (c : ℤ) (ne : c ≠ 0) :
    ∃ n : ℤ, ∀ m : ℤ, (m^2)^2 ≠ (n^2+c)^2 := by
  refine ⟨|c|+1,fun m eq => ?_⟩
  have a := le_abs_self c
  have b := neg_le_abs c
  have h : |c| + 1 > 0 := by omega
  have pos : 0 < (|c|+1)^2+c := by nlinarith [sq_nonneg |c|]
  have r : |m|^2 = (|c|+1)^2+c := by
    rw [sq_abs]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_right (by nlinarith [sq_nonneg m])
  have lo : |c| < |m| := by
    by_contra! bad
    nlinarith [abs_nonneg m]
  have hi : |m| < |c|+2 := by
    by_contra! bad
    nlinarith [abs_nonneg c]
  rw [show |m| = |c|+1 by omega] at r
  omega

include B ord comp scalar in
theorem pure_degree_zero {x : S} (pure : star x = -x)
    (sq : ∀ n : ℤ, ∃ m : ℤ, m^2 = δ ((n : S)+x)) : x = 0 := by
  by_contra ne
  obtain ⟨z,nz,anti⟩ := pure_conjugator B S ord pure ne
  have dz := degree_ne_zero B S ord δ comp scalar nz
  obtain ⟨c,hc⟩ := fixed_integer B S ord (x := x * star x) (by rw [star_mul,star_star])
  have nc : c ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hc
    exact mul_ne_zero ne (star_ne_zero.mpr ne) hc
  obtain ⟨n,gap⟩ := square_gap c nc
  obtain ⟨m,hm⟩ := sq n
  have same : δ ((n:S)+x) = δ ((n:S)-x) := by
    apply mul_left_cancel₀ dz
    rw [← comp,mul_comm (δ z),← comp,mul_add,sub_mul,anti,Int.cast_comm,sub_eq_add_neg]
  have norm : ((n:S)+x)*((n:S)-x) = ((n^2+c : ℤ) : S) := by
    rw [Int.cast_add,Int.cast_pow,← hc,pure,mul_neg,pow_two,add_mul,mul_sub,
      mul_sub,Int.cast_comm n x]
    abel
  apply gap m
  rw [hm,pow_two,show δ ((n:S)+x) * δ ((n:S)+x) = δ ((n:S)+x) * δ ((n:S)-x) from
    congrArg (δ ((n:S)+x) * ·) same,← comp,norm,scalar]

include B ord comp scalar in
theorem scalar_polarizations {A : Type} [AddCommGroup A] (p : A →+ S)
    {h : A} (one : p h = 1) (sq : ∀ a, ∃ m : ℤ, m^2 = δ (p a)) (a : A) :
    ∃ n : ℤ, p a = (n : S) := by
  apply fixed_integer B S ord
  symm
  apply sub_eq_zero.mp
  apply pure_degree_zero B S ord δ comp scalar (by rw [star_sub,star_star,neg_sub])
  obtain ⟨t,ht⟩ := fixed_integer B S ord (x := p a + star (p a))
    (by rw [star_add,star_star,add_comm])
  intro n
  have eq : p (n • h + (a + a - t • h)) = (n : S) + (p a - star (p a)) := by
    rw [map_add,map_sub,map_add,map_zsmul,map_zsmul,one,zsmul_eq_mul,zsmul_eq_mul,
      mul_one,mul_one,← ht]
    abel
  rw [← eq]
  exact sq _

end
end ACSP.Hermitian.Orders
