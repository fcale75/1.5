import ACSP.NewLevelGenerators

/-! # Invariance by an upper unipotent subgroup as a support condition -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

/-- The Kirillov realization, with a character of conductor the integers. -/
structure Model (τ : G →* Y ≃ₗ[ℂ] Y) (p : Pˣ) where
  small : ‖p.val‖ < 1
  decompose : ∀ t : Pˣ, ∃ (i : ℤ) (u : Pˣ), ‖u.val‖ = 1 ∧ t = p^i * u
  ψ : P →+ Additive ℂˣ
  integral : ∀ t : P, ‖t‖ ≤ 1 → ψ t = 0
  primitive : ∃ z : P, ‖z‖ * ‖p.val‖ = 1 ∧ ψ z ≠ 0
  f : Y →ₗ[ℂ] (Pˣ → ℂ)
  inj : Function.Injective f
  act : ∀ y t b, f (τ (upper b) y) t = (ψ (t.val*b)).toMul.val * f y t
  diag : ∀ y t u, f (τ (torus u 1) y) t = f y (t*u)
  ω : Pˣ →* ℂˣ
  center : ∀ y u, τ (torus u u) y = (ω u).val • y

theorem norm_shell (p : Pˣ) (i : ℤ) {u : Pˣ} (hu : ‖u.val‖ = 1) :
    ‖(p^i*u).val‖ = ‖p.val‖^i := by
  rw [Units.val_mul,norm_mul,hu,mul_one,Units.val_zpow_eq_zpow_val,norm_zpow]

namespace Model
variable (M : Model τ p)

theorem pos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero

theorem upper_iff (y : Y) (b : ℕ) :
    (∀ z, ‖z‖ ≤ ‖p.val‖^b → τ (upper z) y = y) ↔
      ∀ i : ℤ, i < -(b:ℤ) → ∀ u : Pˣ, ‖u.val‖ = 1 → M.f y (p^i*u) = 0 := by
  have pos := Kirillov.Model.pos (p := p)
  constructor
  · intro fixed i hi u hu
    let t := p^i*u
    obtain ⟨z,hz,nz⟩ := M.primitive
    have bound : ‖z/t.val‖ ≤ ‖p.val‖^b := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr t.ne_zero)]
      apply le_of_mul_le_mul_right _ pos
      rw [hz,norm_shell p i hu,← zpow_natCast,← zpow_add₀ pos.ne',← zpow_add_one₀ pos.ne']
      exact one_le_zpow_of_nonpos₀ pos M.small.le (by omega)
    have a := M.act y t (z/t.val)
    rw [fixed _ bound,mul_div_cancel₀ _ t.ne_zero] at a
    by_contra ne
    apply nz
    exact Additive.toMul.injective (Units.ext (mul_right_cancel₀ (show M.f y t ≠ 0 from ne)
      (a.symm.trans (one_mul _).symm)))
  intro vanish z hz
  apply M.inj
  ext t
  obtain ⟨i,u,hu,rfl⟩ := M.decompose t
  rw [M.act]
  by_cases hi : i < -(b:ℤ)
  · rw [vanish i hi u hu,mul_zero]
  have int : ‖(p^i*u).val * z‖ ≤ 1 := by
    rw [norm_mul,norm_shell p i hu]
    apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ ‖p.val‖^i)).trans
    rw [← zpow_natCast,← zpow_add₀ pos.ne']
    exact zpow_le_one₀ pos M.small.le (by omega)
  rw [M.integral _ int]
  exact one_mul _

end Model
end
end ACSP.ClassSet.Kirillov
