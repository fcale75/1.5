import ACSP.ConeHeight

/-! # The absolute norm divided by the largest absolute value to the field degree -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

local notation "d" => Module.finrank ℚ K
open NumberField.mixedEmbedding

def normRatio (x : 𝓞 K) := |fieldNorm x| / height x ^ d

theorem ratio_bounds (x : 𝓞 K) : 0 ≤ normRatio x ∧ normRatio x ≤ 1 := by
  have h := height_nonneg x
  unfold normRatio
  exact ⟨by positivity,div_le_one_of_le₀ (norm_height x) (by positivity)⟩

theorem ratio_mul (x : 𝓞 K) : normRatio x * height x ^ d = |fieldNorm x| := by
  by_cases e : x = 0
  · simp [e,normRatio,fieldNorm]
  exact div_mul_cancel₀ _ (pow_pos (height_pos e) d).ne'

theorem height_power_change (x z : 𝓞 K) (le : height z ≤ height x) :
    |height x ^ d - height z ^ d| * height x ≤ (d:ℝ) * height (x-z) * height x ^ d := by
  have diff : |height x-height z| ≤ height (x-z) := by
    unfold height
    simpa only [map_sub] using abs_norm_sub_norm_le (mixedEmbedding K x) (mixedEmbedding K z)
  have h := prod_error (Finset.univ : Finset (Fin d))
    (f := fun _ => (height x : ℂ)) (g := fun _ => (height z : ℂ)) (height_nonneg x)
    (by intro; simp [abs_of_nonneg (height_nonneg _)])
    (by intro; simpa [abs_of_nonneg (height_nonneg _)] using le)
    (B := height (x-z)) (by intro; rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact diff)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

theorem ratio_step (x z : 𝓞 K) (le : height z ≤ height x) (pos : 0 < height x) :
    |normRatio x-normRatio z| * height x ≤ 2 * (d:ℝ) * height (x-z) := by
  have m : |(normRatio x-normRatio z) * height x ^ d| ≤
      |fieldNorm x - fieldNorm z| + |height x ^ d - height z ^ d| := by
    have e : (normRatio x-normRatio z) * height x ^ d =
        (|fieldNorm x| - |fieldNorm z|) - normRatio z * (height x ^ d - height z ^ d) := by
      rw [sub_mul,ratio_mul x,mul_sub,ratio_mul z]
      ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add (abs_abs_sub_abs_le _ _) ?_)
    rw [abs_mul,abs_of_nonneg (ratio_bounds z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ratio_bounds z).2
  rw [abs_mul,abs_of_pos (pow_pos pos d)] at m
  have b := mul_le_mul_of_nonneg_right m pos.le
  apply le_of_mul_le_mul_right _ (pow_pos pos d)
  linarith [height_power_change x z le,norm_difference x z le_rfl le]

theorem ratio_change (x z : 𝓞 K) :
    |normRatio x-normRatio z| * height x ≤ 2 * (d:ℝ) * height (x-z) := by
  have h := height_nonneg (x-z)
  rcases (height_nonneg x).eq_or_lt with e|pos
  · rw [← e,mul_zero]
    positivity
  rcases le_total (height z) (height x) with le|le
  · exact ratio_step x z le pos
  apply (mul_le_mul_of_nonneg_left le (abs_nonneg _)).trans
  rw [abs_sub_comm,← height_neg (x-z),neg_sub]
  exact ratio_step z x le (pos.trans_le le)

end
end ACSP.PrimeSeries
