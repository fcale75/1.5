import ACSP.CommonQuadraticValue

/-! # A ternary representation as a product of two binary norms -/
namespace ACSP.QuadraticForms
noncomputable section
variable {F : Type} [Field F] {A B a b c t : F}

def NormProduct (A B t : F) : Prop :=
  ∃ x y z w : F, (x^2 - A*y^2) * (z^2 - B*w^2) = t

variable [CharZero F]

theorem Three.product (h : Three a b c t) (na : a ≠ 0) (nt : t ≠ 0) :
    NormProduct (-b/a) (c/t) (t/a) := by
  obtain ⟨d,nd,⟨x,y,hx⟩,z,w,hz⟩ := h.common na nt
  refine ⟨x,y,z*t/d,w*t/d,?_⟩
  have e : x^2 - (-b/a)*y^2 = d/a := by field_simp; linear_combination hx
  have f : (z*t/d)^2 - c/t*(w*t/d)^2 = t/d := by
    field_simp
    linear_combination hz
  rw [e,f]
  field_simp

theorem NormProduct.three (na : a ≠ 0) (nt : t ≠ 0)
    (h : NormProduct (-b/a) (c/t) (t/a)) : Three a b c t := by
  obtain ⟨x,y,z,w,e⟩ := h
  let m := z^2 - c/t*w^2
  have nm : m ≠ 0 := right_ne_zero_of_mul (e.trans_ne (div_ne_zero nt na))
  have eq : (x^2 - -b/a*y^2)*m = t/a := e
  have u : (a*x^2+b*y^2)*m = t := by field_simp at eq; linear_combination eq
  have v : t*z^2+ -c*w^2 = t*m := by unfold m; field_simp; ring
  exact Two.join (a := a) (b := b) ⟨x*m,y*m,by linear_combination m*u⟩
    ⟨z,w,v⟩ (mul_ne_zero nt nm)

end
end ACSP.QuadraticForms
