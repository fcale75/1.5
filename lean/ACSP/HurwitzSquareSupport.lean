import ACSP.HurwitzLocalScale

/-! # The support bound from a diagonal congruence shear -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)

theorem integral_square {x : P} (h : (p:P)*x^2 ∈ O) : x ∈ O := by
  rw [PadicInt.mem_subring_iff,norm_mul,norm_pow,Padic.norm_p] at h
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have bound : ‖x‖^2 ≤ (p:ℝ) := by
    simpa using (inv_mul_le_iff₀ (by linarith : 0 < (p:ℝ))).mp h
  rw [PadicInt.mem_subring_iff,← zpow_zero (p:ℝ),Padic.norm_le_pow_iff_norm_lt_pow_add_one]
  rw [zero_add,zpow_one]
  by_contra! ge
  nlinarith

theorem scale_bound (x : P) (h : c.val * (p:P) * x^2 ∈ O) :
    x / R.s.val ∈ O := by
  apply integral_square
  have hu : ((R.u⁻¹).val:P) ∈ O := (R.u⁻¹).val.property
  have hd : (R.d:P) ∈ O := R.d.property
  have eq : (p:P)*(x/R.s.val)^2 =
      2 * (c.val * (p:P) * x^2) * R.d * ((R.u⁻¹).val:P) := by
    rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero 2 R.s.ne_zero)]
    calc
      _ = (p:P)*x^2 * ((R.u.val:P)*((R.u⁻¹).val:P)) := by
        rw [← PadicInt.coe_mul,Units.mul_inv,PadicInt.coe_one,mul_one]
      _ = _ := by rw [← R.relation]; ring
  rw [eq]
  exact (PadicInt.subring p).mul_mem
    ((PadicInt.subring p).mul_mem ((PadicInt.subring p).mul_mem (by simp) h) hd) hu

end
end ACSP.Hurwitz.LocalModel
