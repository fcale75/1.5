import ACSP.NormProduct
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Descent of a binary norm from the field obtained by adjoining √(AB) -/
namespace ACSP.QuadraticForms
noncomputable section
variable {F : Type} [Field F] {A B a b c t : F}

theorem NormProduct.combine (h : NormProduct A B t) (na : A ≠ 0)
    {r : F} (hr : r^2 = A*B) : ∃ u v : F, u^2-A*v^2 = t := by
  obtain ⟨x,y,z,w,e⟩ := h
  refine ⟨x*z+r*y*w,y*z+x*r*w/A,?_⟩
  rw [← e]
  field_simp
  linear_combination (A*y^2-x^2)*w^2*hr

theorem NormProduct.map (h : NormProduct A B t) {L : Type} [Field L] (f : F →+* L) :
    NormProduct (f A) (f B) (f t) := by
  obtain ⟨x,y,z,w,e⟩ := h
  exact ⟨f x,f y,f z,f w,by rw [← e]; simp⟩

theorem NormProduct.factor (na : A ≠ 0) {x y z w : F} (cross : x*y = A*z*w)
    (e : x^2 + A*B*y^2 - A*(z^2 + A*B*w^2) = t) : NormProduct A B t := by
  rw [← e]
  by_cases nx : x = 0
  · subst x
    rw [zero_mul,eq_comm,mul_eq_zero,mul_eq_zero] at cross
    rcases cross with (bad|rfl)|rfl
    · contradiction
    · exact ⟨A*w,y,0,1,by ring⟩
    exact ⟨0,1,z,y,by ring⟩
  refine ⟨x,z,1,A*w/x,?_⟩
  field_simp
  linear_combination -A*B*(x*y+A*z*w)*cross

local notation "L" => QuadraticAlgebra F (A*B) 0
local notation "ι" => algebraMap F (L)

theorem NormProduct.descend [CharZero F] (na : A ≠ 0)
    (h : ∃ u v : L, u^2-(ι) A*v^2 = (ι) t) : NormProduct A B t := by
  obtain ⟨u,v,e⟩ := h
  have re := congrArg QuadraticAlgebra.re e
  have im := congrArg QuadraticAlgebra.im e
  simp only [sq,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
    zero_mul,mul_zero,add_zero] at re im
  exact NormProduct.factor (x := u.re) (y := u.im) (z := v.re) (w := v.im) na
    (by linear_combination im/2) (by linear_combination re)

end
end ACSP.QuadraticForms
