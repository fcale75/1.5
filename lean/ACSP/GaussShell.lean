import ACSP.DivisionExponentUnique

/-! # The operator obtained by integrating a representation over a norm shell -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

variable {χ : D →+ Additive kˣ} {y z : Dˣ}

/-- A radius at which the representation and additive character are
constant on each ball used in the integral over the shell of y. -/
structure Resolves (χ : D →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E) (y : Dˣ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  ker : ∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1
  triv : ∀ w : D, ‖w‖ < δ * ‖y.val‖ → χ w = 0

theorem Resolves.of_pairs (pos : 0 < δ) (le : δ ≤ 1)
    (ker : ∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1)
    (triv : ∀ w : D, ‖w‖ < δ → χ (w*y.val) = 0) : Resolves χ τ y δ := by
  refine ⟨pos,le,ker,fun w hw => ?_⟩
  have h : ‖w*y.val⁻¹‖ < δ := by
    rw [norm_mul,norm_inv,← div_eq_mul_inv,div_lt_iff₀ (norm_pos_iff.mpr y.ne_zero)]
    exact hw
  simpa only [inv_mul_cancel_right₀ y.ne_zero] using triv _ h

theorem Resolves.pair (h : Resolves χ τ y δ) (w : D) (hw : ‖w‖ < δ) :
    χ (w*y.val) = 0 := by
  apply h.triv
  rw [norm_mul]
  exact mul_lt_mul_of_pos_right hw (norm_pos_iff.mpr y.ne_zero)

theorem Resolves.near (h : Resolves χ τ y δ) {a b : Dˣ} (hb : ‖b.val‖ = ‖y.val‖)
    (near : ‖a.val-b.val‖ < δ * ‖y.val‖) : χ a.val = χ b.val ∧ τ a = τ b := by
  refine ⟨sub_eq_zero.mp ((map_sub χ _ _).symm.trans (h.triv _ near)),?_⟩
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  apply h.ker
  rw [Units.val_mul,show a.val * (b⁻¹).val - 1 = (a.val-b.val) * (b⁻¹).val by
    rw [sub_mul,Units.mul_inv],norm_mul,Units.val_inv_eq_inv_val,norm_inv,hb,
    ← div_eq_mul_inv,div_lt_iff₀ (norm_pos_iff.mpr y.ne_zero)]
  exact near

def shellSum (χ : D →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (S : UnitReps D δ) (y : Dˣ) : Module.End k E :=
  ∑ i, (χ (S.rep i * y).val).toMul.val • (τ (S.rep i * y)).toLinearMap

theorem shellSum_apply (S : UnitReps D δ) (x : E) :
    shellSum χ τ S y x = ∑ i, (χ (S.rep i * y).val).toMul.val • τ (S.rep i * y) x := by
  simp [shellSum,LinearMap.sum_apply]

theorem shellSum_coefficient (S : UnitReps D δ) (x : E) (l : E →ₗ[k] k) :
    l (shellSum χ τ S y x) = unitSum χ τ (τ y x) l S y.val := by
  rw [shellSum_apply,map_sum]
  simp only [unitSum,map_smul,smul_eq_mul,Units.val_mul,map_mul,LinearEquiv.mul_apply]

end
end ACSP.OddDivision
