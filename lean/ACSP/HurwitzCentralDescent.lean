import ACSP.HurwitzPlaneCohomology

/-! # Descent of a primitive through a central quotient

If x is central in the kernel, subtract the equations for (x,g)
and (g,x), then compare with x=1. The difference d(x)−d(1) is
invariant. No normalization of the two-cocycle is needed.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {Q X : Type} [Group Q] [Group X]
    {V : Type} [AddCommGroup V] [Module k V]
    (τ : Q →* V ≃ₗ[k] V)

def InjectiveTwo (p : X →* Q) : Prop :=
  ∀ β, Two τ β → (∃ c, ∀ x y, β (p x) (p y) = boundary (τ.comp p) c x y) →
    ∃ d, ∀ x y, β x y = boundary τ d x y

theorem central_descent (p : G →* Q) (onto : Function.Surjective p)
    (central : ∀ x, p x = 1 → ∀ g, x*g = g*x) (free : NoFixed τ)
    (β : Q → Q → V) (c : G → V)
    (h : ∀ x y, β (p x) (p y) = boundary (τ.comp p) c x y) :
    ∃ d, ∀ x y, β x y = boundary τ d x y := by
  have ker (x : G) (hx : p x = 1) : c x = c 1 := by
    apply sub_eq_zero.mp
    apply free
    intro q
    obtain ⟨g,rfl⟩ := onto q
    have e (z : G) (hz : p z = 1) :
        defect β 1 (p g) = -diff (τ.comp p) g (c z) := by
      have t := defect_boundary (τ.comp p) c (central z hz g)
      rw [defect,← h,← h,hz,diff,MonoidHom.comp_apply,hz,map_one] at t
      change β 1 (p g) - β (p g) 1 = c g - c g - _ at t
      rw [sub_self,zero_sub] at t
      exact t
    have u := neg_injective ((e x hx).symm.trans (e 1 (map_one p)))
    rw [diff,diff,MonoidHom.comp_apply,sub_eq_sub_iff_add_eq_add] at u
    rw [map_sub,sub_eq_sub_iff_add_eq_add]
    exact u.trans (add_comm _ _)
  have same (x y : G) (he : p x = p y) : c x = c y := by
    have z : p (x⁻¹*y) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    have s := h x (x⁻¹*y)
    have t := h x 1
    rw [z,boundary,ker _ z,mul_inv_cancel_left] at s
    rw [map_one,boundary,mul_one] at t
    exact (sub_right_inj.mp (s.symm.trans t)).symm
  choose r hr using onto
  refine ⟨fun g => c (r g),?_⟩
  intro x y
  have e := h (r x) (r y)
  rw [boundary,MonoidHom.comp_apply,hr,hr,same (r x*r y) (r (x*y))
    (by rw [map_mul,hr,hr,hr])] at e
  exact e

end
end ACSP.Hurwitz.Inflation
