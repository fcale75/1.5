import ACSP.OrthogonalComplement
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Fixing a nondegenerate subspace in an isotropic quadratic space

Pair each reflection with one of equal length in the orthogonal complement.
When g x - x has zero length, first send g x to -x and then reflect in x.
-/
namespace ACSP.Cayley.Orthogonal
open Module
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (sym : ∀ x y, B x y = B y x)
    (W : Submodule F V)
    (rep : ∀ v, B v v ≠ 0 → ∃ w, B w w = B v v ∧ ∀ y ∈ W, B w y = 0)
    (P : Module.End F V → Prop)
    (step : ∀ g v w, B v v ≠ 0 → B w w = B v v →
      P ((reflect B w).comp ((reflect B v).comp g)) → P g)

include sym in
theorem carry_difference {u v : V} (same : B u u = B v v)
    (nz : B (u - v) (u - v) ≠ 0) : reflect B (u - v) u = v := by
  have h : 2 / B (u-v) (u-v) * B (u-v) u = 1 := by
    rw [div_mul_eq_mul_div,div_eq_one_iff_eq nz]
    simp only [map_sub,LinearMap.sub_apply,same,sym v u]
    ring
  rw [reflect_apply,h,one_smul,sub_sub_cancel]

include sym rep step in
theorem paired_correction (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y)
    (v : V) (nv : B v v ≠ 0) (x t : V) (ht : t ∈ W) (mv : reflect B v (g x) = t) :
    ∃ h : Module.End F V, (∀ y z, B (h y) (h z) = B y z) ∧ h x = t ∧
      (∀ y ∈ W, g y = y → B v y = 0 → h y = y) ∧ (P h → P g) := by
  obtain ⟨w,eq,perp⟩ := rep v nv
  refine ⟨(reflect B w).comp ((reflect B v).comp g),fun y z =>
    (reflect_form B sym (eq.trans_ne nv) _ _).trans
      ((reflect_form B sym nv _ _).trans (iso y z)),?_,?_,step g v w nv eq⟩
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,mv,reflect_apply,perp t ht,
      mul_zero,zero_smul,sub_zero]
  intro y hy fix zero
  rw [LinearMap.comp_apply,LinearMap.comp_apply,fix,reflect_apply B v,zero,
    mul_zero,zero_smul,sub_zero,reflect_apply,perp y hy,mul_zero,zero_smul,sub_zero]

include sym rep step in
theorem fix_vector [CharZero F] (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y)
    (x : V) (hx : x ∈ W) (nx : B x x ≠ 0) :
    ∃ h : Module.End F V, (∀ y z, B (h y) (h z) = B y z) ∧ h x = x ∧
      (∀ y ∈ W, g y = y → B x y = 0 → h y = y) ∧ (P h → P g) := by
  by_cases n : B (g x - x) (g x - x) ≠ 0
  · obtain ⟨h,ok,f,keep,back⟩ := paired_correction B sym W rep P step g iso _ n x x hx
      (carry_difference B sym (iso x x) n)
    refine ⟨h,ok,f,fun y hy fy xy => keep y hy fy ?_,back⟩
    have e := iso x y
    rw [fy] at e
    rw [map_sub,LinearMap.sub_apply,e,sub_self]
  have z := not_ne_iff.mp n
  have np : B (g x - -x) (g x - -x) ≠ 0 := by
    have e : B (g x - -x) (g x - -x) + B (g x - x) (g x - x) = 4 * B x x := by
      simp only [sub_neg_eq_add,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,iso]
      ring
    rw [z,add_zero] at e
    exact e.trans_ne (mul_ne_zero (by norm_num) nx)
  obtain ⟨h,ok,f,keep,back⟩ := paired_correction B sym W rep P step g iso _ np x (-x)
    (W.neg_mem hx) (carry_difference B sym (by rw [map_neg B x,LinearMap.neg_apply,map_neg,neg_neg,iso]) np)
  have last : reflect B x (h x) = x := by
    rw [f,map_neg,reflect_apply,div_mul_cancel₀ _ nx,two_smul]
    abel
  obtain ⟨k,kok,kf,kkeep,kback⟩ := paired_correction B sym W rep P step h ok x nx x x hx last
  refine ⟨k,kok,kf,fun y hy fy xy => kkeep y hy (keep y hy fy ?_) xy,back ∘ kback⟩
  have e := iso x y
  rw [fy] at e
  rw [sub_neg_eq_add,map_add,LinearMap.add_apply,e,xy,add_zero]

end
end ACSP.Cayley.Orthogonal
