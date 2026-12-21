import ACSP.PicardTower

/-!
# Equivariant sections of restriction

When a component splits under refinement, the operation of extending
by zero need not commute with pullback. Restriction to the identity
component does commute with pullback. To split this surjection,
average any linear section over the finite group acting at the
prescribed level. Its order is invertible in the coefficient field.
-/
namespace ACSP.Picard
open Module

variable {k X Y L : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Group L]

theorem averaged_section [Finite L] (unit : (Nat.card L : k) ≠ 0)
    (ρ : L →* X ≃ₗ[k] X) (r : X →ₗ[k] Y) (onto : Function.Surjective r)
    (respect : ∀ g : L, ∀ x y : X, r x = r y → r (ρ g x) = r (ρ g y)) :
    ∃ s : Y →ₗ[k] X, (∀ y, r (s y) = y) ∧ ∀ g x, ρ g (s (r x)) = s (r (ρ g x)) := by
  classical
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at unit
  obtain ⟨a,ha⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have lift (y : Y) : r (a y) = y := DFunLike.congr_fun ha y
  let T (g : L) := (ρ g⁻¹).toLinearMap.comp
    (a.comp (r.comp ((ρ g).toLinearMap.comp a)))
  let s := (Fintype.card L : k)⁻¹ • ∑ g, T g
  have value (g : L) (x : X) : T g (r x) = ρ g⁻¹ (a (r (ρ g x))) := by
    change ρ g⁻¹ (a (r (ρ g (a (r x))))) = _
    rw [respect _ _ x (lift _)]
  refine ⟨s,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    have term (g : L) : r (T g (r x)) = r x := by
      rw [value,respect _ _ (ρ g x) (lift _),← LinearEquiv.mul_apply,← map_mul,
        inv_mul_cancel,map_one]
      rfl
    rw [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
    simp only [term,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ unit _
  · intro h x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.sum_apply,
      map_smul,map_sum]
    congr 1
    symm
    apply Fintype.sum_equiv (Equiv.mulRight h)
    intro g
    change T g (r (ρ h x)) = ρ h (T (g*h) (r x))
    rw [value,value,← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul,
      mul_inv_rev,mul_inv_cancel_left]

end ACSP.Picard
