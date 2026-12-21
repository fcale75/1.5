import ACSP.UnitCutoff

/-! # Normalization on unit orbits and variation of the denominator -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

local notation "d" => Module.finrank ℚ K
variable {D : ℝ}

def normalized (h : Covers K D) : UnitWeight K where
  val x := cutoff D x / orbitSum D x
  pos x := div_nonneg (cutoff_nonneg _ _) (tsum_nonneg fun _ => cutoff_nonneg _ _)
  total x hx := by
    simp_rw [orbit_invariant]
    have nz : orbitSum D x ≠ 0 := (zero_lt_one.trans_le (orbit_ge h hx)).ne'
    exact (div_self nz) ▸ (cutoff_summable h.1 x).hasSum.div_const (orbitSum D x)

theorem normalized_balanced (h : Covers K D) : (normalized h).Balanced D := by
  intro x ne
  apply cutoff_balanced
  intro zero
  exact ne (by simp [normalized,zero])

theorem cutoff_le_total (h : Covers K D) (x : 𝓞 K) : cutoff D x ≤ orbitSum D x := by
  simpa [orbitSum] using (cutoff_summable h.1 x).le_tsum 1 (fun v _ => cutoff_nonneg _ _)

theorem normalized_le (h : Covers K D) (x : 𝓞 K) : (normalized h).val x ≤ cutoff D x := by
  by_cases z : x = 0
  · simp [z,normalized,cutoff_zero]
  exact div_le_self (cutoff_nonneg _ _) (orbit_ge h z)

theorem quotient_change {a b c e : ℝ} (hc : 1 ≤ c) (he : 1 ≤ e) (hb : 0 ≤ b) (le : b ≤ e) :
    |a/c-b/e| ≤ |a-b| + |c-e| := by
  have pc := zero_lt_one.trans_le hc
  have pe := zero_lt_one.trans_le he
  have eq : a/c-b/e = ((a-b)+(b/e)*(e-c))/c := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos pc]
  refine (div_le_self (abs_nonneg _) hc).trans ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
  rw [abs_mul,abs_of_nonneg (div_nonneg hb pe.le),abs_sub_comm e c]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pe).mpr le)

def changeBound (D : ℝ) (y : 𝓞 K) (u : (𝓞 K)ˣ) :=
  D * (2 * (d:ℝ) * height (y*u.val)) * height (u⁻¹).val

theorem changeBound_nonneg (hd : 1 ≤ D) (y : 𝓞 K) (u : (𝓞 K)ˣ) :
    0 ≤ changeBound D y u :=
  mul_nonneg (mul_nonneg (zero_le_one.trans hd) (mul_nonneg (by positivity)
    (height_nonneg _))) (height_nonneg _)

theorem translate_cutoff_change (hd : 1 ≤ D) (x y : 𝓞 K) (u : (𝓞 K)ˣ) :
    |cutoff D ((x+y)*u.val) - cutoff D (x*u.val)| * height x ≤ changeBound D y u := by
  have height_le : height x ≤ height (x*u.val) * height (u⁻¹).val := by
    simpa only [mul_assoc,Units.mul_inv,mul_one] using height_mul (x*u.val) (u⁻¹).val
  have change := cutoff_change hd (x*u.val) ((x+y)*u.val)
  rw [add_mul,← sub_sub,sub_self,zero_sub,height_neg,abs_sub_comm] at change
  rw [add_mul]
  refine (mul_le_mul_of_nonneg_left height_le (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right change (height_nonneg _)

theorem denominator_change (hd : 1 ≤ D) {x y : 𝓞 K} (hx : cutoff D x ≠ 0)
    (hy : cutoff D (x+y) ≠ 0) :
    |orbitSum D (x+y) - orbitSum D x| * height x ≤
      ∑ u ∈ smallUnits K D, changeBound D y u := by
  rw [cutoff_sum hd hy,cutoff_sum hd hx,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (height_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => translate_cutoff_change hd x y u

end
end ACSP.PrimeSeries
