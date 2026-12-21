import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Squares in an anisotropic orthogonal group

If g moves x, reflection in v = g x - x gives h = rᵥ g fixing x
and all vectors fixed by g. Then g² = rᵥ r_{h v} h².
The two vectors in each pair have exactly the same length.
-/
namespace ACSP.Cayley.Orthogonal
open Module
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F)

def reflect (v : V) : Module.End F V :=
  LinearMap.id - ((2 / B v v) • B v).smulRight v

theorem reflect_apply (v x : V) :
    reflect B v x = x - (2 / B v v * B v x) • v := rfl

variable (sym : ∀ x y, B x y = B y x) (an : ∀ x : V, x ≠ 0 → B x x ≠ 0)

include sym in
theorem reflect_form {v : V} (nv : B v v ≠ 0) (x y : V) :
    B (reflect B v x) (reflect B v y) = B x y := by
  simp only [reflect_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,sym x v]
  field_simp
  ring

theorem reflect_twice {v : V} (nv : B v v ≠ 0) (x : V) :
    reflect B v (reflect B v x) = x := by
  rw [reflect_apply,reflect_apply,map_sub,map_smul,smul_eq_mul]
  have c : 2 / B v v * (B v x - 2 / B v v * B v x * B v v) =
      -(2 / B v v * B v x) := by field_simp; ring
  rw [c,neg_smul,sub_neg_eq_add,sub_add_cancel]

def fixed (g : Module.End F V) := LinearMap.ker (g - LinearMap.id)

theorem mem_fixed {g : Module.End F V} {x : V} : x ∈ fixed g ↔ g x = x := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

include sym an in
theorem increase (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y)
    {x : V} (moved : g x ≠ x) :
    fixed g < fixed ((reflect B (g x - x)).comp g) := by
  have nv := an _ (sub_ne_zero.mpr moved)
  constructor
  · intro y hy
    rw [mem_fixed] at hy ⊢
    have eq := iso x y
    rw [hy] at eq
    have hz : B (g x - x) y = 0 := by rw [map_sub B,LinearMap.sub_apply,eq,sub_self]
    rw [LinearMap.comp_apply,hy,reflect_apply,hz,mul_zero,zero_smul,sub_zero]
  · intro le
    apply moved
    apply mem_fixed.mp
    apply le
    rw [mem_fixed,LinearMap.comp_apply,reflect_apply]
    have e : 2 / B (g x - x) (g x - x) * B (g x - x) (g x) = 1 := by
      rw [div_mul_eq_mul_div,div_eq_one_iff_eq nv]
      simp only [map_sub,LinearMap.sub_apply,iso,sym x (g x)]
      ring
    rw [e,one_smul,sub_sub_cancel]

include sym an in
theorem square_induction [FiniteDimensional F V] (P : Module.End F V → Prop) (one : P LinearMap.id)
    (pair : ∀ v w, B v v ≠ 0 → B w w = B v v →
      ∀ k, P k → P ((reflect B v).comp ((reflect B w).comp k)))
    (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y) : P (g.comp g) := by
  by_cases e : ∀ x, g x = x
  · have eq : g = LinearMap.id := LinearMap.ext e
    rw [eq,LinearMap.id_comp]
    exact one
  push Not at e
  obtain ⟨x,moved⟩ := e
  let v := g x - x
  let h := (reflect B v).comp g
  have nv : B v v ≠ 0 := an v (sub_ne_zero.mpr moved)
  have ih (y z) : B (h y) (h z) = B y z :=
    (reflect_form B sym nv (g y) (g z)).trans (iso y z)
  have eq (y) : reflect B v (h y) = g y := reflect_twice B nv (g y)
  have comm (y) : reflect B (h v) (h y) = h (reflect B v y) := by
    rw [reflect_apply,reflect_apply,ih,ih,map_sub h y,map_smul h]
  have fact : g.comp g = (reflect B v).comp ((reflect B (h v)).comp (h.comp h)) := by
    ext y
    simp only [LinearMap.comp_apply,comm,eq]
  rw [fact]
  exact pair v (h v) nv (ih v v) _ (square_induction P one pair h ih)
termination_by finrank F V - finrank F (fixed g)
decreasing_by
  have lt : finrank F (fixed g) < finrank F (fixed h) :=
    Submodule.finrank_lt_finrank_of_lt (increase B sym an g iso moved)
  have le := (fixed h).finrank_le
  change finrank F V - finrank F (fixed h) < finrank F V - finrank F (fixed g)
  omega

variable {G A E : Type} [Group G] [CommGroup A] [AddCommGroup E] [Module F E]
    (ρ : G →* (E ≃ₗ[F] E)) (j : V → E) (χ : G →* A)

include sym an in
theorem square_lift [FiniteDimensional F V]
    (pairs : ∀ v w, B v v ≠ 0 → B w w = B v v →
      ∃ a : G, χ a ^ 4 = 1 ∧ ∀ y, ρ a (j y) = j (reflect B v (reflect B w y)))
    (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y) :
    ∃ a : G, χ a ^ 4 = 1 ∧ ∀ y, ρ a (j y) = j (g (g y)) := by
  let P := fun k : Module.End F V => ∃ a : G, χ a ^ 4 = 1 ∧ ∀ y, ρ a (j y) = j (k y)
  refine square_induction B sym an P ⟨1,by simp,fun y => by simp⟩ ?_ g iso
  intro v w nv ew k hk
  obtain ⟨a,ha,ea⟩ := pairs v w nv ew
  obtain ⟨b,hb,eb⟩ := hk
  refine ⟨a*b,by rw [map_mul,mul_pow,ha,hb,one_mul],fun y => ?_⟩
  rw [map_mul,LinearEquiv.mul_apply,eb,ea]
  rfl

include sym an in
theorem eighth [FiniteDimensional F V]
    (pairs : ∀ v w, B v v ≠ 0 → B w w = B v v →
      ∃ a : G, χ a ^ 4 = 1 ∧ ∀ y, ρ a (j y) = j (reflect B v (reflect B w y)))
    (kernel : ∀ a : G, (∀ y, ρ a (j y) = j y) → χ a ^ 4 = 1)
    (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y)
    (b : G) (action : ∀ y, ρ b (j y) = j (g y)) : χ b ^ 8 = 1 := by
  obtain ⟨a,ha,ea⟩ := square_lift B sym an ρ j χ pairs g iso
  have e := kernel (a⁻¹ * (b*b)) (fun y => by
    rw [map_mul,map_mul,map_inv,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
      action,action,← ea]
    exact (ρ a).symm_apply_apply _)
  rw [map_mul,map_inv,map_mul,mul_pow,inv_pow,ha,inv_one,one_mul,← pow_two,← pow_mul] at e
  exact e

end
end ACSP.Cayley.Orthogonal
