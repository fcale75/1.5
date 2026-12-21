import ACSP.TranslationDecay

/-! # A uniform estimate for changes in inverse powers -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)


open Real

theorem change_ordered {a b s : ℝ} (ha : 1 ≤ a) (ab : a ≤ b)
    (hs : 1 < s) (ht : s < 2) :
    |a^(-s) - b^(-s)| ≤ 2 * |a-b| / (a*b) := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le ab
  have le : b^(-s) ≤ a^(-s) := Real.rpow_le_rpow_of_nonpos pa ab (by linarith)
  have small : a^(-s) ≤ 1/a := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have exp : (a/b)^2 ≤ (a/b)^s := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (div_le_one_of_le₀ ab pb.le) ht.le
  have inv : a^(-s) * (a/b)^s = b^(-s) := by
    rw [Real.div_rpow pa.le pb.le,Real.rpow_neg pa.le,Real.rpow_neg pb.le,← mul_div_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos pa _).ne',one_div]
  rw [abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonpos (sub_nonpos.mpr ab)]
  calc
    _ = a^(-s) * (1-(a/b)^s) := by rw [mul_sub,mul_one,inv]
    _ ≤ a^(-s) * (1-(a/b)^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1/a * (1-(a/b)^2) := mul_le_mul_of_nonneg_right small (by
      have h : a/b ≤ 1 := (div_le_iff₀ pb).mpr (by linarith)
      nlinarith [show 0 < a/b by positivity])
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (b-a)]

theorem inverse_power_change {a b s : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : 1 < s) (ht : s < 2) :
    |a^(-s) - b^(-s)| ≤ 2 * |a-b| / (a*b) := by
  rcases le_total a b with h|h
  · exact change_ordered ha h hs ht
  rw [abs_sub_comm,abs_sub_comm a b,mul_comm a b]
  exact change_ordered hb h hs ht

theorem weighted_change {a b s u v H P C D M : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : 1 < s) (ht : s < 2) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hh : 0 ≤ H) (pp : 0 ≤ P) (dd : 0 ≤ D) (mm : 0 ≤ M)
    (ap : P ≤ D*a) (bp : P ≤ D*b) (ch : |a-b| * H ≤ M * P) (cw : |u-v| * H ≤ C) :
    |u*a^(-s) - v*b^(-s)| * (P*H) ≤ 2*M*D^2 + C*D := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have step : |u*a^(-s) - v*b^(-s)| ≤ 2 * |a-b| / (a*b) + |u-v| * (1/b) := by
    rw [show u*a^(-s) - v*b^(-s) = u*(a^(-s)-b^(-s)) + (u-v)*b^(-s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_pos (Real.rpow_pos_of_pos pb _)]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hu').trans
      (inverse_power_change ha hb hs ht)) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  refine (mul_le_mul_of_nonneg_right step (mul_nonneg pp hh)).trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos pa pb)]
    calc
      _ = 2 * (|a-b| * H) * P := by ring
      _ ≤ 2 * (M * P) * P := by gcongr
      _ = 2 * M * (P*P) := by ring
      _ ≤ 2 * M * (D*a*(D*b)) := by gcongr
      _ = _ := by ring
  · rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ pb]
    calc
      _ = |u-v| * H * P := by ring
      _ ≤ C * (D*b) := mul_le_mul cw bp pp (by exact (mul_nonneg (abs_nonneg _) hh).trans cw)
      _ = _ := by ring

end
end ACSP.PrimeSeries
