import ACSP.HurwitzNormOne

/-!
# Orthogonality at the two isotropic coordinate lines

An integral isometry fixing the first line has equal first and last
diagonal entries, both units. If it fixes the last line too, it is
one of the rotations.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem entry (g : Linear) (r s : Fin 3) : mat g r s ∈ order := g.property.1 r s

theorem pairing (g : Linear) (r s : Fin 3) :
    star (mat g 2 r) * mat g 0 s + star (mat g 1 r) * mat g 1 s +
      star (mat g 0 r) * mat g 2 s = J r s := by
  have e := congrArg (fun A : M => A r s) (isometry g)
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply] at e
  simpa [J,add_assoc] using e

theorem middle_zero {g : Linear} {r : Fin 3} (hr : J r r = 0)
    (h : mat g 2 r = 0 ∨ mat g 0 r = 0) : mat g 1 r = 0 := by
  have e := pairing g r r
  rcases h with a | a <;>
    simp only [hr,a,star_zero,zero_mul,mul_zero,zero_add,add_zero,star_mul_self] at e <;>
    exact normSq_eq_zero.mp (congrArg QuaternionAlgebra.re e)

theorem unit_cancel {l m : Q} (a : l ∈ order) (b : m ∈ order) (h : star l*m = 1) :
    normSq l = 1 ∧ l = m := by
  have n := norm_unit (conjugate_integral a) b h
  rw [normSq_star] at n
  have e := congrArg (fun z => l*z) h
  rw [← mul_assoc,self_mul_star,n,coe_one,one_mul,mul_one] at e
  exact ⟨n,e.symm⟩

theorem corners {g : Linear} (h : mat g 2 0 = 0) :
    normSq (mat g 0 0) = 1 ∧ mat g 0 0 = mat g 2 2 := by
  have e := pairing g 0 2
  rw [h,middle_zero (by rfl) (.inl h),star_zero,zero_mul,zero_mul,zero_add,zero_add] at e
  exact unit_cancel (entry g 0 0) (entry g 2 2) e

theorem last_row {g : Linear} (h : mat g 2 0 = 0) : mat g 2 1 = 0 := by
  have e := pairing g 0 1
  rw [h,middle_zero (by rfl) (.inl h),star_zero,zero_mul,zero_mul,zero_add,zero_add] at e
  have t := congrArg (fun z => mat g 0 0 * z) e
  rwa [← mul_assoc,self_mul_star,(corners h).1,coe_one,one_mul,show J 0 1 = 0 by rfl,mul_zero] at t

theorem diagonal_of_corners {g : Linear} (h : mat g 2 0 = 0) (k : mat g 0 2 = 0) :
    mat g = D (mat g 0 0) (mat g 1 1) := by
  have b := middle_zero (g := g) (r := 2) (by rfl) (.inr k)
  have c := middle_zero (g := g) (r := 0) (by rfl) (.inl h)
  have e := pairing g 2 1
  rw [k,b,star_zero,zero_mul,zero_mul,add_zero,add_zero,← (corners h).2] at e
  have t := congrArg (fun z => mat g 0 0 * z) e
  rw [← mul_assoc,self_mul_star,(corners h).1,coe_one,one_mul,show J 2 1 = 0 by rfl,mul_zero] at t
  ext r s : 1
  fin_cases r <;> fin_cases s <;> simp [D,h,k,t,b,c,last_row h,(corners h).2]

open ACSP.Hurwitz.Words.Thirteen

theorem rotation_of_corners {g : Linear} (h : mat g 2 0 = 0) (k : mat g 0 2 = 0) :
    ∃ x ∈ Subgroup.closure rotationsSet, cusp x = project g := by
  have e := pairing g 1 1
  rw [last_row h,star_zero,zero_mul,mul_zero,zero_add,add_zero] at e
  have n := (unit_cancel (entry g 1 1) (entry g 1 1) e).1
  obtain ⟨y,hy,x,hx,ex⟩ := all_rotations (entry g 0 0) (entry g 1 1) (corners h).1 n
  rw [mat_inj (hy.trans (diagonal_of_corners h k).symm)] at ex
  exact ⟨x,hx,ex⟩


end
end ACSP.Hurwitz.Arithmetic
