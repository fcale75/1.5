import ACSP.KirillovUnitCharacters

/-! # Two compact tests for the direct and dual zeta integrals -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

theorem unit_eigen {χ : Pˣ →* ℂˣ} {x : Y}
    (hx : ∀ t : Pˣ, M.f x t = if ‖t.val‖ = 1 then (χ t).val else 0)
    (u : Pˣ) (hu : ‖u.val‖ = 1) :
    τ (torus u 1) x = (χ u).val • x := by
  apply M.inj
  ext t
  rw [M.diag,map_smul,Pi.smul_apply,smul_eq_mul,hx,hx,Units.val_mul,norm_mul,hu,mul_one]
  split
  · rw [map_mul,Units.val_mul,mul_comm]
  exact (mul_zero _).symm

include M in
theorem power_norm (i : ℤ) : ‖(p^i).val‖ = 1 ↔ i = 0 := by
  rw [Units.val_zpow_eq_zpow_val,norm_zpow,zpow_eq_one_iff_right₀ (norm_nonneg _) M.small.ne]

variable [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem direct_test (sm : Smooth τ) :
    ∃ y : Y, radial τ y ∧ ∀ i : ℤ, M.direct y i = if i = 0 then 1 else 0 := by
  obtain ⟨x,hx⟩ := M.unit_character sm 1 (.inl rfl)
  refine ⟨x,fun u hu => ?_,fun i => ?_⟩
  · simpa using M.unit_eigen hx u hu
  simp only [direct,hx,M.power_norm,MonoidHom.one_apply,Units.val_one]

theorem dual_test (sm : Smooth τ) :
    ∃ y : Y, radial τ y ∧ ∀ i : ℤ, M.dual y i = if i = 0 then 1 else 0 := by
  obtain ⟨x,hx⟩ := M.unit_character sm M.ω (.inr rfl)
  refine ⟨τ (swap P) x,fun u hu => ?_,fun i => ?_⟩
  · have e : torus u 1 * swap P = torus u u * swap P * torus u⁻¹ 1 := by
      apply Units.ext
      simp only [Units.val_mul,torus_val]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [swap,Matrix.mul_apply,Fin.sum_univ_two]
    rw [← LinearEquiv.mul_apply,← map_mul,e,map_mul,LinearEquiv.mul_apply,
      M.unit_eigen hx u⁻¹ (by rw [Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]),
      map_mul,LinearEquiv.mul_apply,M.center,map_smul,map_inv,← mul_smul,Units.mul_inv,one_smul]
  have sq : swap P * swap P = 1 := mul_inv_cancel (swap P)
  rw [dual,← LinearEquiv.mul_apply,← map_mul,sq,map_one,
    show (1 : Y ≃ₗ[ℂ] Y) x = x from rfl,hx]
  simp only [M.power_norm]
  split
  · exact Units.inv_mul _
  exact mul_zero _

end Model
end
end ACSP.ClassSet.Kirillov
