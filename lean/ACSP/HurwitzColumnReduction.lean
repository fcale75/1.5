import ACSP.HurwitzOrthogonality

/-!
# Reduction of an isotropic column with unit bottom entry

A horizontal translation kills the middle entry. Isotropy then
makes the remaining quotient purely imaginary, hence an integral
combination of i, j and k. A central translation finishes the reduction.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem pure_integral {x : Q} (h : x ∈ order) (e : x + star x = 0) :
    ∃ u v w : ℤ, u • i + v • j + w • k = x := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have z := congrArg QuaternionAlgebra.re e
  simp [coord] at z
  refine ⟨b-a,c-a,-a,?_⟩
  apply Quaternion.ext <;> simp [i,j,k,zsmul_eq_mul,coord] <;> linarith

theorem pure_quotient {x c : Q} (hc : normSq c = 1) (e : star c*x + star x*c = 0) :
    -(x*star c) + star (-(x*star c)) = 0 := by
  have z := congrArg (fun u => c*u*star c) e
  simp only [mul_add,add_mul,mul_zero,zero_mul,← mul_assoc,self_mul_star,hc,coe_one,one_mul] at z
  rw [mul_assoc (c * star x) c,self_mul_star,hc,coe_one,mul_one] at z
  rw [star_neg,star_mul,star_star,← neg_add,z,neg_zero]

theorem horizontal {b : Q} (hb : b ∈ order) :
    ∃ y : Linear, project y ∈ cusp.range ∧ ∃ a, mat y = T b a := by
  obtain ⟨a,b,c,d,rfl⟩ := hb
  obtain ⟨x,y,hy,e⟩ := translation_word a b c d 0 0 0
  exact ⟨y,⟨_,hy.symm⟩,x,e⟩

theorem vertical {x : Q} (hx : x ∈ order) (e : x + star x = 0) :
    ∃ y : Linear, project y ∈ cusp.range ∧ mat y = T 0 x := by
  obtain ⟨u,v,w,rfl⟩ := pure_integral hx e
  obtain ⟨y,hy,ey⟩ := central_word u v w
  exact ⟨y,⟨_,hy.symm⟩,ey⟩

theorem row_preserved (b a : Q) (A : M) (r : Fin 3) :
    (T b a * A) 2 r = A 2 r := by
  simp [T,Matrix.mul_apply,Fin.sum_univ_succ]

theorem reduce_column (g : Linear) (r : Fin 3) (hr : J r r = 0)
    (hc : normSq (mat g 2 r) = 1) :
    ∃ y : Linear, project y ∈ cusp.range ∧ mat (y*g) 0 r = 0 ∧
      ∀ t, mat (y*g) 2 t = mat g 2 t := by
  obtain ⟨u,hu,a,eu⟩ := horizontal
    (order.neg_mem (order.mul_mem (entry g 1 r) (conjugate_integral (entry g 2 r))))
  have bottom (t) : mat (u*g) 2 t = mat g 2 t := by rw [mat_mul,eu,row_preserved]
  have mid : mat (u*g) 1 r = 0 := by
    rw [mat_mul,eu]
    simp [T,Matrix.mul_apply,Fin.sum_univ_succ,mul_assoc,star_mul_self,hc]
  have p := pairing (u*g) r r
  rw [mid,star_zero,zero_mul,add_zero,hr] at p
  have n : normSq (mat (u*g) 2 r) = 1 := by rw [bottom,hc]
  obtain ⟨v,hv,ev⟩ := vertical
    (order.neg_mem (order.mul_mem (entry (u*g) 0 r) (conjugate_integral (entry (u*g) 2 r))))
    (pure_quotient n p)
  refine ⟨v*u,by rw [map_mul]; exact cusp.range.mul_mem hv hu,?_,?_⟩
  · rw [mul_assoc,mat_mul v,ev]
    simp [T,Matrix.mul_apply,Fin.sum_univ_succ,mul_assoc,star_mul_self,n]
  intro t
  rw [mul_assoc,mat_mul v,ev,row_preserved,bottom]


end
end ACSP.Hurwitz.Arithmetic
