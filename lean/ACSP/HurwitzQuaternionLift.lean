import ACSP.HurwitzQuaternionMap

/-! # Lifting a quaternion group whose three axes are cyclically permuted -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

namespace Extension
variable {p : E →* G} (X : Extension p k)

include X in
theorem commutes_with_square {x y : E} (h : Commute (p x) (p y)) : Commute x (y*y) := by
  have e := X.square_eq (x := x*y*x⁻¹) (y := y) (by
    rw [map_mul,map_mul,map_inv,h.eq,mul_inv_cancel_right])
  apply mul_right_cancel (b := x⁻¹)
  rw [mul_inv_cancel_right]
  exact Eq.trans (by group) e

include X in
theorem rotated_square {x y t : E} (c : Commute (p (x*x)) (p t))
    (h : p (t*t) * p x = p y * p (t*t)) : x*x = y*y := by
  have e := X.square_eq (x := t*t*x*(t*t)⁻¹) (y := y) (by
    rw [map_mul,map_mul,map_inv,h,mul_inv_cancel_right])
  rw [← e]
  calc
    x*x = (t*t)*(x*x)*(t*t)⁻¹ := by
      rw [← (X.commutes_with_square c).eq,mul_inv_cancel_right]
    _ = _ := by group

include X in
theorem quaternion_lift (f : L →* G) (i j t : L)
    (sq₁ : i*i = j*j) (sq₂ : i*j*(i*j) = j*j)
    (c : Commute (i*i) t)
    (first : t*t*i = j*(t*t)) (second : t*t*j = i*j*(t*t)) :
    Lifts p (f.comp (quaternionMap i j sq₁ sq₂)) := by
  obtain ⟨x,hx⟩ := X.sur (f i)
  obtain ⟨y,hy⟩ := X.sur (f j)
  obtain ⟨u,hu⟩ := X.sur (f t)
  have cent : Commute (p (x*x)) (p u) := by
    rw [map_mul,hx,← map_mul,hu]
    exact c.map f
  have one : x*x = y*y := X.rotated_square cent (by
    rw [map_mul,hu,hx,hy,← map_mul,← map_mul,first,map_mul])
  have two : y*y = x*y*(x*y) := X.rotated_square (t := u) (by rw [← one]; exact cent) (by
    rw [map_mul,map_mul,hu,hx,hy,← map_mul,← map_mul,← map_mul,second,map_mul])
  refine ⟨quaternionMap x y one two.symm,?_⟩
  rintro (a|a)
  · change p (x^a.val) = f (i^a.val)
    rw [map_pow,hx,map_pow]
  change p (y*x^a.val) = f (j*i^a.val)
  rw [map_mul,map_pow,hx,hy,map_mul,map_pow]

end Extension
end
end ACSP.Hurwitz.Multiplier
