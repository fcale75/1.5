import ACSP.PlaneDilation

/-! # Conjugation by the lifted Weyl elements -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

theorem conj_product {G : Type} [Group G] (u v z : G) :
    u*v*z*(u*v)⁻¹ = u*(v*z*v⁻¹)*u⁻¹ := by group

omit [CharZero K] in
theorem conj_eq {u v : M} (e : proj u = proj v) (z : M) :
    u * z * u⁻¹ = v * z * v⁻¹ := by
  have h := commutator_lifts (central c) e (rfl : proj z = proj z)
  rw [commutatorElement_def,commutatorElement_def] at h
  exact mul_right_cancel h

theorem torus_y (a : Kˣ) (t : K) :
    T i c a * Y i c t * (T i c a)⁻¹ = Y i c (a.inv^2*t) := by
  have e : proj (T i c a * W i c 1) = proj (W i c 1 * T i c a⁻¹) := by
    rw [map_mul,map_mul,proj_t,proj_t,proj_w]
    have f := w_one_h i a⁻¹
    rw [inv_inv] at f
    exact (mul_inv_eq_iff_eq_mul.mp f).symm
  have f := conj_eq c e (X i c (-t))
  rw [conj_product,conj_product,
    weyl_one_x,neg_neg,torus_x,weyl_one_x,mul_neg,neg_neg] at f
  exact f

theorem weyl_one_y (t : K) :
    W i c 1 * Y i c t * (W i c 1)⁻¹ = X i c (-t) := by
  have e : Commute (T i c (-1)) (X i c (-t)) := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [torus_x]
    simp
  have f := e.inv_left.eq
  rw [t_eq,w_inv,_root_.mul_inv_rev,inv_inv] at f
  have h := weyl_one_x i c (-t)
  rw [neg_neg] at h
  rw [← h,← mul_assoc,← mul_assoc,f]
  group

theorem weyl_torus (a : Kˣ) : W i c a = T i c a * W i c 1 := by
  rw [t_eq,w_inv,inv_mul_cancel_right]

theorem weyl_x (a : Kˣ) (t : K) :
    W i c a * X i c t * (W i c a)⁻¹ = Y i c (-(a.inv^2*t)) := by
  rw [weyl_torus,conj_product,
    weyl_one_x,torus_y,mul_neg]

theorem weyl_y (a : Kˣ) (t : K) :
    W i c a * Y i c t * (W i c a)⁻¹ = X i c (-(a.val^2*t)) := by
  rw [weyl_torus,conj_product,
    weyl_one_y,torus_x,mul_neg]

end RankOne

end
end ACSP.Sp

