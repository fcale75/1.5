import ACSP.OrbitTensorProduct
import Mathlib.Algebra.BigOperators.Pi

/-! # Field-valued fibres of the affine quotient are single orbits -/
namespace ACSP.FreeAction
open scoped TensorProduct
noncomputable section
variable {B G : Type} [CommRing B] [Group G] (ρ : G →* (B ≃+* B))
set_option maxHeartbeats 1300000
local notation "A" => (fixed ρ : Type)

variable {K : Type} [Field K] [Finite G]

omit [Group G] in
theorem one_factor [Algebra B K] (v : (G → B) →ₐ[B] K) :
    ∃ g : G, ∀ x, v x = algebraMap B K (x g) := by
  classical
  let _ := Fintype.ofFinite G
  let e (g : G) : G → B := Pi.single g 1
  have sum : ∑ g, e g = 1 := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  have some : ∃ g, v (e g) ≠ 0 := by
    by_contra! h
    have eq := congrArg v sum
    simp [map_sum,h] at eq
  obtain ⟨g,hg⟩ := some
  refine ⟨g,fun x => ?_⟩
  have eq : e g * x = e g * algebraMap B (G → B) (x g) := by
    ext i
    by_cases hi : i = g
    · subst i
      rfl
    · simp [e,hi]
  exact mul_left_cancel₀ hg (by rw [← map_mul,eq,map_mul,AlgHom.commutes])

theorem same_orbit (h : free ρ) (x y : B →+* K) (e : ∀ a : A, x a = y a) :
    ∃ g : G, ∀ b, y b = x (ρ g b) := by
  let _ := Fintype.ofFinite G
  let := x.toAlgebra
  let := (x.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : B →ₐ[A] K := { y with commutes' := fun a => (e a).symm }
  let v := AlgHom.liftEquiv A B B K u
  let q := graphEquiv ρ h
  obtain ⟨g,hg⟩ := one_factor (v.comp q.symm.toAlgHom)
  refine ⟨g,fun b => ?_⟩
  have eq := hg (q (1 ⊗ₜ[A] b))
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply] at eq
  change v (1 ⊗ₜ[A] b) = x (components ρ (1 ⊗ₜ[A] b) g) at eq
  rw [components_eval,one_mul] at eq
  change u b = _
  simpa only [v,AlgHom.liftEquiv_tmul,one_smul] using eq

end
end ACSP.FreeAction
