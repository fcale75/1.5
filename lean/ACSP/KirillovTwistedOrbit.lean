import ACSP.KirillovNewvector

/-! # A compact family of unipotent translates with common value at one -/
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

def translate (y : Y) (b : P) : Y := ((M.ψ b).toMul⁻¹).val • τ (upper b) y

theorem translate_value (y : Y) (b : P) (t : Pˣ) :
    M.f (M.translate y b) t = (M.ψ ((t.val-1)*b)).toMul.val * M.f y t := by
  rw [translate,map_smul,Pi.smul_apply,smul_eq_mul,M.act,sub_mul,one_mul,map_sub]
  change _ = ((M.ψ (t.val*b)).toMul / (M.ψ b).toMul).val * _
  rw [div_eq_mul_inv,Units.val_mul,mul_comm _ ((M.ψ b).toMul⁻¹).val,mul_assoc]

theorem translate_add (y : Y) (a b : P) :
    M.translate (M.translate y b) a = M.translate y (a+b) := by
  apply M.inj
  ext t
  rw [translate_value,translate_value,translate_value,mul_add,map_add]
  exact (mul_assoc _ _ _).symm

theorem translate_injective (a : P) : Function.Injective (fun y => M.translate y a) := by
  intro y z h
  exact (τ (upper a)).injective (smul_right_injective _ (Units.ne_zero ((M.ψ a).toMul⁻¹)) h)

theorem character_lc : IsLocallyConstant M.ψ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  filter_upwards [Metric.ball_mem_nhds b zero_lt_one] with a ha
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact M.integral _ (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp ha).le)

variable [ProperSpace P]

theorem orbit_finite (sm : Smooth τ) (y : Y) (r : ℝ) :
    (M.translate y '' Metric.closedBall 0 r).Finite := by
  have lc : IsLocallyConstant (M.translate y) :=
    (M.character_lc.prodMk ((sm y).comp_continuous continuous_upper)).comp
      (fun z => (z.1.toMul⁻¹).val • z.2)
  let _ : CompactSpace (Metric.closedBall (0:P) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  rw [← Set.range_domRestrict]
  exact (lc.comp_continuous continuous_subtype_val).range_finite

end Model
end
end ACSP.ClassSet.Kirillov
