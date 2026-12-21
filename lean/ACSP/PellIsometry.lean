import ACSP.PellRotation

/-! # The adjoint of a scalar rotation is the conjugate rotation -/
namespace ACSP.Arithmetic.Pell
open NumberField NumberField.Units
noncomputable section
open Hermitian Hermitian.QuaternionModel Module
variable {F D I : Type} [Field F] [DivisionRing D] [Algebra F D] [DecidableEq I]
    {r : F} {l j : I}
local notation "E" => QuadraticAlgebra F r 0
local notation "f" => algebraMap F D
variable [Fintype I] [StarRing D] (B : QuaternionModel F D) {d : I → Fˣ}
    (ne : l ≠ j) (scale : (d l).val = -r * (d j).val)

include ne scale in
theorem adjoint (u : E) (x y : I → D) :
    (B.hermitian d).h (rotate l j u x) y = (B.hermitian d).h x (rotate l j (star u) y) := by
  let a (k : I) := rotate l j u x k * (f) (d k).val * star (y k)
  let b (k : I) := x k * (f) (d k).val * star (rotate l j (star u) y k)
  change ∑ k, a k = ∑ k, b k
  have split (g : I → D) : ∑ k, g k =
      g l + g j + ∑ k ∈ (Finset.univ.erase l).erase j, g k := by
    rw [add_assoc,Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩),
      Finset.add_sum_erase _ g (Finset.mem_univ l)]
  rw [split,split b]
  congr 1
  · unfold a b
    rw [left,right ne,left,right ne]
    simp only [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,zero_mul,add_zero,
      star_add,star_mul,B.star_scalar,add_mul,mul_add,← mul_assoc]
    simp only [mul_assoc (x l) ((f) _) ((f) _),mul_assoc (x j) ((f) _) ((f) _),← map_mul]
    rw [mul_comm u.re (d l).val,mul_comm u.re (d j).val,
      show u.im * (d l).val = (d j).val * (r * -u.im) by rw [scale]; ring,
      show r*u.im * (d j).val = (d l).val * -u.im by rw [scale]; ring]
    abel
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨nj,hk⟩ := Finset.mem_erase.mp hk
  have nl := (Finset.mem_erase.mp hk).1
  unfold a b
  rw [away nl nj,away nl nj]

omit [Fintype I] [StarRing D] in
include ne in
theorem reverse (u : E) (one : u * star u = 1) :
    (rotate l j u (D := D)).comp (rotate l j (star u)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,rotate_mul ne,one,rotate_one]
  rfl

def isometry (u : E) (one : u * star u = 1) (ne : l ≠ j)
    (scale : (d l).val = -r * (d j).val) : (B.hermitian d).group := by
  have e : star u * star (star u) = 1 := by rw [star_star,mul_comm,one]
  have h : (rotate l j (star u) (D := D)).comp (rotate l j u) = LinearMap.id := by
    simpa only [star_star] using reverse (D := D) ne (star u) e
  refine ⟨LinearEquiv.ofLinearMap (rotate l j u) (rotate l j (star u))
    (reverse ne u one) h,?_⟩
  intro x y
  change (B.hermitian d).h (rotate l j u x) (rotate l j u y) = _
  rw [adjoint B ne scale,rotate_mul ne,mul_comm (star u),one,rotate_one]

theorem powers (u : E) (one : u * star u = 1) (n : ℕ) (x : I → D) :
    ((isometry B u one ne scale)^n).val x = rotate l j (u^n) x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,rotate_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Subgroup.coe_mul,LinearEquiv.mul_apply,ih]
    exact rotate_mul ne u (u^n) x

end
end ACSP.Arithmetic.Pell
