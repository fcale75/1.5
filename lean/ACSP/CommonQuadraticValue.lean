import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/-! # Nonzero common values of two diagonal forms -/
namespace ACSP.QuadraticForms
noncomputable section
variable {K : Type} [Field K] {a b c d t : K}

def Two (a b t : K) : Prop := ∃ x y : K, a*x^2+b*y^2 = t
def Three (a b c t : K) : Prop := ∃ x y z : K, a*x^2+b*y^2+c*z^2 = t

theorem Two.scale (h : Two a b d) (r : K) : Two a b (d*r^2) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨x*r,y*r,by ring⟩

theorem Three.scale (h : Three a b c d) (r : K) : Three a b c (d*r^2) := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨x*r,y*r,z*r,by ring⟩

variable [CharZero K]

/-- Move away from a zero common value by parametrizing the conic
a x² + t y² = t through (0,1). -/
theorem move (ha : a ≠ 0) (ht : t ≠ 0) :
    ∃ x y : K, x ≠ 0 ∧ a*x^2+t*y^2 = t := by
  have aux : ∃ r : K, r ≠ 0 ∧ a*r^2+t ≠ 0 := by
    by_cases e : a*1^2+t = 0
    · refine ⟨2,(by norm_num : (2:K) ≠ 0),fun h => ha ?_⟩
      linear_combination h/3 - e/3
    exact ⟨1,one_ne_zero,e⟩
  obtain ⟨r,nr,h⟩ := aux
  refine ⟨2*r*t/(a*r^2+t),(a*r^2-t)/(a*r^2+t),
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) nr) ht) h,?_⟩
  field_simp
  ring

theorem Three.common (h : Three a b c t) (ha : a ≠ 0) (ht : t ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ Two a b d ∧ Two t (-c) d := by
  obtain ⟨x,y,z,e⟩ := h
  by_cases eq : a*x^2+b*y^2 = 0
  · rw [eq,zero_add] at e
    obtain ⟨u,v,n,hv⟩ := move ha ht
    refine ⟨a*u^2,mul_ne_zero ha (pow_ne_zero _ n),⟨u,0,by ring⟩,1,z*v,?_⟩
    linear_combination -hv - v^2 * e
  exact ⟨_,eq,⟨x,y,rfl⟩,1,z,by linear_combination -e⟩

/-- If the last coordinate in the second representation is zero
after homogenization, the ternary form contains a hyperbolic plane. -/
theorem Two.join (f : Two a b d) (g : Two t (-c) d) (nd : d ≠ 0) : Three a b c t := by
  obtain ⟨x,y,h⟩ := f
  obtain ⟨z,w,e⟩ := g
  by_cases nz : z = 0
  · rw [nz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at e
    let u := (t/d+1)/2
    let v := (t/d-1)/2
    refine ⟨x*u,y*u,w*v,?_⟩
    calc
      _ = d*u^2-d*v^2 := by linear_combination u^2*h - v^2*e
      _ = t := by unfold u v; field_simp; ring
  refine ⟨x/z,y/z,w/z,?_⟩
  field_simp
  linear_combination h - e

theorem Two.universal (f : Two a b (-c)) (nc : c ≠ 0) (t : K) : Three a b c t :=
  f.join ⟨0,1,by ring⟩ (neg_ne_zero.mpr nc)

end
end ACSP.QuadraticForms

