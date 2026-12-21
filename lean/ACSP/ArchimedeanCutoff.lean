import ACSP.NormalizedCutoff

/-! # Weights with a uniform translation estimate -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

local notation "d" => Module.finrank ℚ K
variable {D : ℝ}

theorem normalized_change (h : Covers K D) (x y : 𝓞 K) :
    |(normalized h).val (x+y) - (normalized h).val x| * height x ≤
      D * (2 * (d:ℝ) * height y) + ∑ u ∈ smallUnits K D, changeBound D y u := by
  have first : |cutoff D (x+y)-cutoff D x| * height x ≤ D * (2 * (d:ℝ) * height y) := by
    have e := cutoff_change h.1 x (x+y)
    rwa [← sub_sub,sub_self,zero_sub,height_neg,abs_sub_comm] at e
  have second : 0 ≤ ∑ u ∈ smallUnits K D, changeBound D y u :=
    Finset.sum_nonneg fun u _ => changeBound_nonneg h.1 y u
  by_cases hx : cutoff D x = 0
  · have zero : (normalized h).val x = 0 := by simp [normalized,hx]
    rw [zero,sub_zero,abs_of_nonneg ((normalized h).pos _)]
    rw [hx,sub_zero,abs_of_nonneg (cutoff_nonneg _ _)] at first
    exact le_add_of_le_of_nonneg
      ((mul_le_mul_of_nonneg_right (normalized_le h _) (height_nonneg x)).trans first) second
  by_cases hy : cutoff D (x+y) = 0
  · have zero : (normalized h).val (x+y) = 0 := by simp [normalized,hy]
    rw [zero,zero_sub,abs_neg,abs_of_nonneg ((normalized h).pos _)]
    rw [hy,zero_sub,abs_neg,abs_of_nonneg (cutoff_nonneg _ _)] at first
    exact le_add_of_le_of_nonneg
      ((mul_le_mul_of_nonneg_right (normalized_le h _) (height_nonneg x)).trans first) second
  have nz : x ≠ 0 := fun e => hx (by rw [e,cutoff_zero])
  have nzy : x+y ≠ 0 := fun e => hy (by rw [e,cutoff_zero])
  have step := quotient_change (a := cutoff D (x+y)) (orbit_ge h nzy)
    (orbit_ge h nz) (cutoff_nonneg _ _) (cutoff_le_total h x)
  refine (mul_le_mul_of_nonneg_right step (height_nonneg x)).trans ?_
  rw [add_mul]
  exact add_le_add first (denominator_change h.1 hx hy)

theorem normalized_slow (h : Covers K D) : (normalized h).Slow := by
  intro y
  have hd := zero_le_one.trans h.1
  have hy := height_nonneg y
  refine ⟨_,?_,Eventually.of_forall (fun x => normalized_change h x y)⟩
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun u _ => changeBound_nonneg h.1 y u)

/-- Normalize the positive part of D |N x|/H(x)^d − 1 by summing
over unit multiples of x. The unit theorem supplies D. -/
theorem archimedean_weights : ArchimedeanWeights := by
  intro F _ _
  obtain ⟨B,h⟩ := exists_cutoff F
  exact ⟨normalized h,B,zero_lt_one.trans_le h.1,normalized_balanced h,normalized_slow h⟩

theorem finite_limits : FiniteLimits :=
  archimedean_weights.translation.classes.finiteLimits

theorem norm_twists : NormTwists := finite_limits.regular

end
end ACSP.PrimeSeries
