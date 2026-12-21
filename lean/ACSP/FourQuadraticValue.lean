import ACSP.CommonQuadraticValue

/-! # Splitting four variables into two and three with a common value -/
namespace ACSP.QuadraticForms
noncomputable section
variable {K : Type} [Field K] {a b c d t : K}

variable [CharZero K] {e : K}

def Four (a b c e t : K) : Prop := ∃ x y z w : K, a*x^2+b*y^2+c*z^2+e*w^2 = t

theorem Four.common (h : Four a b c e t) (ha : a ≠ 0) (ht : t ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ Two a b d ∧ Three t (-c) (-e) d := by
  obtain ⟨x,y,z,w,eq⟩ := h
  by_cases f : a*x^2+b*y^2 = 0
  · rw [f,zero_add] at eq
    obtain ⟨u,v,n,hv⟩ := move ha ht
    refine ⟨a*u^2,mul_ne_zero ha (pow_ne_zero _ n),⟨u,0,by ring⟩,1,z*v,w*v,?_⟩
    linear_combination -hv - v^2 * eq
  exact ⟨_,f,⟨x,y,rfl⟩,1,z,w,by linear_combination -eq⟩

theorem Two.join_four (f : Two a b d) (g : Three t (-c) (-e) d) (nd : d ≠ 0) :
    Four a b c e t := by
  obtain ⟨x,y,h⟩ := f
  obtain ⟨r,z,w,eq⟩ := g
  by_cases nr : r = 0
  · rw [nr,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at eq
    let u := (t/d+1)/2
    let v := (t/d-1)/2
    refine ⟨x*u,y*u,z*v,w*v,?_⟩
    calc
      _ = d*u^2-d*v^2 := by linear_combination u^2*h - v^2*eq
      _ = t := by unfold u v; field_simp; ring
  refine ⟨x/r,y/r,z/r,w/r,?_⟩
  field_simp
  linear_combination h - eq

end
end ACSP.QuadraticForms

