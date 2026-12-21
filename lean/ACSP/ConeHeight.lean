import ACSP.BalancedTranslation

/-! # A unit multiple with height bounded by the geometric mean -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

local notation "d" => Module.finrank ℚ K
open NumberField.mixedEmbedding

theorem mixed_norm (x : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K x) = |fieldNorm x| := by
  rw [mixedEmbedding.norm_eq_norm,← Algebra.coe_norm_int,fieldNorm]
  simp

theorem fieldNorm_unit (x : 𝓞 K) (u : (𝓞 K)ˣ) :
    |fieldNorm (x*u.val)| = |fieldNorm x| := by
  rw [← mixed_norm,← mixed_norm,mul_comm,← unit_smul_eq_iff_mul_eq.mpr rfl,
    norm_unit_smul]

theorem height_mul (x y : 𝓞 K) : height (x*y) ≤ height x * height y := by
  simp only [height,map_mul]
  exact norm_mul_le _ _

open fundamentalCone

theorem cone_height (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 < B ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
      height (x*u.val) ^ Module.finrank ℚ K ≤ B * |fieldNorm (x*u.val)| := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K)
  let D := max C 1
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let n := Module.finrank ℚ K
  have hn : n ≠ 0 := Module.finrank_pos.ne_zero
  refine ⟨D^n,pow_pos hd _,?_⟩
  intro x hx
  have nz : mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 := by
    rw [ne_eq,mixedEmbedding.norm_eq_zero_iff' (K := K) ⟨(x : K),rfl⟩]
    exact (norm_pos_iff.mp (height_pos hx))
  obtain ⟨u,hu⟩ := exists_unit_smul_mem nz
  refine ⟨u,?_⟩
  let z := mixedEmbedding K (x * u.val : 𝓞 K)
  have eq : u • mixedEmbedding K x = z := unit_smul_eq_iff_mul_eq.mpr (mul_comm _ _)
  rw [eq] at hu
  have pp := norm_pos_of_mem hu
  let r := mixedEmbedding.norm z ^ ((n:ℝ)⁻¹)
  have pr : 0 < r := Real.rpow_pos_of_pos pp _
  have pow : r^n = mixedEmbedding.norm z := Real.rpow_inv_natCast_pow pp.le hn
  have inside : r⁻¹ • z ∈ normLeOne K := by
    apply mem_normLeOne.mpr
    refine ⟨smul_mem_of_mem hu (inv_pos.mpr pr).ne',?_⟩
    rw [mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr pr),inv_pow,
      show Module.finrank ℚ K = n from rfl,pow,inv_mul_cancel₀ pp.ne']
  have le : ‖r⁻¹ • z‖ ≤ D := (hC _ inside).trans (le_max_left C 1)
  rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),inv_mul_le_iff₀ pr] at le
  rw [← mixed_norm]
  change ‖z‖ ^ n ≤ D ^ n * mixedEmbedding.norm z
  exact (pow_le_pow_left₀ (norm_nonneg z) le n).trans_eq
    (by rw [mul_pow,pow,mul_comm])

end
end ACSP.PrimeSeries
