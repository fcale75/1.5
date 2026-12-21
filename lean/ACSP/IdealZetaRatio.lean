import ACSP.EulerApproximation

/-! # Ratios of twists of the ideal zeta function -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable (χ : Ideal (𝓞 K) →* ℂ)

def twist (s : ℝ) := ∑' I, χ I * (mass s I : ℂ)

def Z (K : Type) [Field K] [NumberField K] (s : ℝ) :=
  ∑' I : Ideal (𝓞 K), mass s I

theorem twist_trivial (s : ℝ) :
    twist (1 : Ideal (𝓞 K) →* ℂ) s = (Z K s : ℂ) := by
  simp [twist,Z,Complex.ofReal_tsum]

theorem Z_pos (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    0 < Z K s :=
  (show 0 < mass s (⊤ : Ideal (𝓞 K)) from by simp [mass]).trans_le
    ((summable K hs).le_tsum _ (fun I _ => mass_nonneg _ I))

theorem Z_pole (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => (s-1)*Z K s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [Complex.ofReal_re] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [zeta K (show 1 < s from hs),Z]

variable {χ} {s t : ℝ}

theorem finite_euler (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) (nz : twist χ s ≠ 0) :
    Tendsto (fun S : Finset Pl => ∏ v ∈ S, (1 - χ v.asIdeal * (mass s v.asIdeal : ℂ)))
      atTop (𝓝 (twist χ s)⁻¹) := by
  let f := fun I => χ I * (mass s I : ℂ)
  have su : Summable f := (summable K hs).of_norm_bounded fun I => by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg s I)]
    exact mul_le_of_le_one_left (mass_nonneg _ _) (hz I)
  have mul (I J) : f (I*J) = f I * f J := by
    simp only [f,map_mul,mass_mul,Complex.ofReal_mul]
    ring
  have h := euler su mul (by simp [f,mass,← Ideal.one_eq_top])
    (by simp [f,mass,Real.zero_rpow (show -s ≠ 0 by linarith)])
  change Tendsto (fun S : Finset Pl => (∏ v ∈ S, (1 - f v.asIdeal))*twist χ s) _ _ at h
  simpa only [mul_div_cancel_right₀ _ nz,one_div] using h.div_const (twist χ s)

theorem factor_limit (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) (ht : 1 < t)
    (ns : twist χ s ≠ 0) (nt : twist χ t ≠ 0) :
    Tendsto (fun S : Finset Pl => ∏ v ∈ S, factor (χ v.asIdeal)
      (mass s v.asIdeal) (mass t v.asIdeal)) atTop (𝓝 (twist χ s / twist χ t)) := by
  have h := (finite_euler hz ht nt).div (finite_euler hz hs ns) (inv_ne_zero ns)
  simpa only [factor,Finset.prod_div_distrib,inv_div_inv] using! h

theorem major_limit (K : Type) [Field K] [NumberField K] (hs : 1 < s) (ht : 1 < t) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) => ∏ v ∈ S, major
      (mass s v.asIdeal) (mass t v.asIdeal)) atTop (𝓝 (Z K s / Z K t)) := by
  have h := factor_limit (χ := (1 : Ideal (𝓞 K) →* ℂ)) (fun I => by simp) hs ht
    (by rw [twist_trivial]; exact_mod_cast (Z_pos K hs).ne')
    (by rw [twist_trivial]; exact_mod_cast (Z_pos K ht).ne')
  have e := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [twist_trivial,← Complex.ofReal_div,Complex.ofReal_re] at e
  apply e.congr
  intro S
  change Complex.re _ = _
  rw [← Complex.ofReal_re (∏ v ∈ S, major (mass s v.asIdeal) (mass t v.asIdeal)),
    Complex.ofReal_prod]
  simp [factor,major]

end
end ACSP.PrimeSeries
