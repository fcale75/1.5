import ACSP.InversePowerChange

/-! # Stability of the sign near the support of an archimedean weight -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)


local notation "d" => Module.finrank ℚ K

theorem norm_step (x y : 𝓞 K) (h : height y ≤ height x) :
    |fieldNorm (x+y)-fieldNorm x| * height x ≤
      ((d:ℝ) * height y * 2^d) * height x ^ d := by
  have hx := height_nonneg x
  have e : height (x+y) ≤ 2*height x := (height_add _ _).trans (by linarith)
  have b := norm_difference (x+y) x e (by linarith)
  rw [add_sub_cancel_left,mul_pow] at b
  exact (mul_le_mul_of_nonneg_left (by linarith : height x ≤ 2*height x)
    (abs_nonneg _)).trans (by simpa only [mul_assoc] using b)

theorem two_ends {a b P D : ℝ} (hd : 0 < D)
    (large : P ≤ D*|a| ∨ P ≤ D*|b|) (small : 2*D*|a-b| < P) :
    P ≤ (2*D)*|a| ∧ P ≤ (2*D)*|b| ∧ |a-b| < |a| := by
  have t₁ := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub a b) hd.le
  have t₂ := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub b a) hd.le
  rw [abs_sub_comm b a] at t₂
  have e : P ≤ 2*D*|a| ∧ P ≤ 2*D*|b| := by
    rcases large with h|h <;> constructor <;> linarith [mul_nonneg hd.le (abs_nonneg (a-b))]
  exact ⟨e.1,e.2,lt_of_mul_lt_mul_left (small.trans_le e.1) (by positivity)⟩

namespace UnitWeight

/-- Nonzero weights occur away from the coordinate hyperplanes. -/
def Balanced (W : UnitWeight K) (D : ℝ) :=
  ∀ x : 𝓞 K, W.val x ≠ 0 → height x ^ d ≤ D * |fieldNorm x|

theorem endpoints {W : UnitWeight K} {D : ℝ} (hd : 0 < D) (h : W.Balanced D)
    (y : 𝓞 K) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ x : 𝓞 K in cofinite, W.val (x+y) ≠ 0 ∨ W.val x ≠ 0 →
      height x ^ d ≤ E * |fieldNorm (x+y)| ∧ height x ^ d ≤ E * |fieldNorm x| ∧
      |fieldNorm (x+y) - fieldNorm x| < |fieldNorm (x+y)| := by
  let B := 2^d * D
  let M := (d:ℝ) * height y * 2^d
  have hb : 0 < B := by unfold B; positivity
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [height_large K (2*height y),height_large K (2*B*M)] with x hy big
  have le : height y < height x := by linarith [height_nonneg y]
  have hp : 0 < height x := (height_nonneg y).trans_lt le
  intro active
  apply two_ends hb
  · rcases active with e|e
    · left
      have hxy : height x ≤ 2*height (x+y) := by
        have b := height_add (x+y) (-y)
        rw [add_neg_cancel_right,height_neg] at b
        linarith
      calc
        _ ≤ (2*height (x+y))^d := pow_le_pow_left₀ hp.le hxy _
        _ = 2^d * height (x+y)^d := mul_pow _ _ _
        _ ≤ 2^d * (D * |fieldNorm (x+y)|) := mul_le_mul_of_nonneg_left (h _ e) (by positivity)
        _ = _ := by unfold B; ring
    · right
      have le : D ≤ B := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
      exact (h _ e).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_step x y le.le)
    (show 0 ≤ 2*B by positivity)).trans_lt ?_
  calc
    _ = (2*B*M) * height x ^ d := by unfold M; ring
    _ < height x * height x ^ d := mul_lt_mul_of_pos_right big (pow_pos hp _)
    _ = _ := mul_comm _ _

end UnitWeight

end
end ACSP.PrimeSeries
