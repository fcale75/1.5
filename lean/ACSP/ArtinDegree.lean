import ACSP.WeilVanishing

/-! # The valuation of the reciprocity image

Our convention uses arithmetic Frobenius. Its degree is the valuation
of the image because the cyclotomic character takes values in units.
-/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

theorem valuation_of_norm_eq {x y : ℚ_[t]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) :
    x.valuation = y.valuation := by
  have one : 1 < (t : ℝ) := by exact_mod_cast (Fact.out : t.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy] at h
  exact neg_injective ((zpow_right_injective₀ (zero_lt_one.trans one) one.ne') h)

theorem valuation_continuous : Continuous (fun x : ℚ_[t]ˣ => x.val.valuation) := by
  rw [← IsLocallyConstant.iff_continuous,IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(Units.continuous_val.continuousAt (x := x)).eventually
    (Metric.ball_mem_nhds _ (norm_pos_iff.mpr x.ne_zero))] with y hy
  have near : ‖y.val - x.val‖ < ‖x.val‖ := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hy
  apply valuation_of_norm_eq y.ne_zero x.ne_zero
  calc
    ‖y.val‖ = ‖(y.val - x.val) + x.val‖ := by rw [sub_add_cancel]
    _ = ‖x.val‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm near.ne,max_eq_right near.le]

theorem artin_degree (w : W) : (artin t w).val.valuation = w.val.2.toAdd := by
  have unit : ‖(χUnits t w.val.1).val‖ = ‖(1:ℚ_[t])‖ := by
    rw [norm_one]
    exact PadicInt.isUnit_iff.mp (χ t w.val.1).isUnit
  have zero := valuation_of_norm_eq (χUnits t w.val.1).ne_zero one_ne_zero unit
  change ((uniformizer t ^ w.val.2.toAdd / χUnits t w.val.1).val).valuation = _
  rw [Units.val_div_eq_div_val,div_eq_mul_inv,Padic.valuation_mul
      ((uniformizer t ^ w.val.2.toAdd).ne_zero) (inv_ne_zero (χUnits t w.val.1).ne_zero),
    Padic.valuation_inv,zero,Padic.valuation_one,Units.val_zpow_eq_zpow_val,
    Padic.valuation_zpow,show (uniformizer t).val = (t:ℚ_[t]) from rfl,Padic.valuation_p]
  simp

end
end ACSP.Picard.Sim
