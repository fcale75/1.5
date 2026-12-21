import ACSP.RayGeneratorRatio

/-! # Periodicity on each cone of fixed real signs -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Hecke QuadraticForms FiniteIdeles SquareClasses
open scoped Classical nonZeroDivisors NumberField.AdeleRing
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)
local notation "Ad" => 𝔸ᶠ[K]ˣ
local notation "A₀" => (Ideal (𝓞 K))⁰
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion K v
local notation "ιᵥ" v:max => algebraMap K (HeightOneSpectrum.adicCompletion K v)
variable {S : Set (HeightOneSpectrum (𝓞 K))} {q : HeightOneSpectrum (𝓞 K)}
open Hermitian Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
local notation "d" => Module.finrank ℚ K
variable {a : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
namespace Ray
variable (R : Ray a S χ)

theorem period (A : A₀) :
    ∃ p : ℕ, 0 < p ∧ ∀ x y : 𝓞 K, x ∈ A.val → x ≠ 0 → x+y ≠ 0 →
      ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y →
      (∀ σ : K →+* ℝ, 0 < σ (↑(x+y) : K) / σ (x:K)) →
      R.coeff (idealOf A (x+y)) = R.coeff (idealOf A x) := by
  let _ := R.fin.fintype
  choose m hm close using fun i : S => local_modulus A i.property
  let p := ∏ i : S, m i
  refine ⟨p,Finset.prod_pos (fun i _ => hm i),?_⟩
  intro x y hx nx nz div pos
  have hz := A.val.add_mem hx (period_mem A div)
  have dv (i : S) : (m i : 𝓞 K) ∣ y := by
    have sub : m i ∣ p := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    exact dvd_trans (Nat.cast_dvd_cast (dvd_mul_of_dvd_right sub A.val.absNorm)) div
  by_cases ax : Away S (idealOf A x)
  · exact R.coeff_eq A hx hz nx nz pos ax fun v hv => close ⟨v,hv⟩ x y hx nx ax (dv _)
  by_cases az : Away S (idealOf A (x+y))
  · symm
    refine R.coeff_eq A hz hx nz nx (fun σ => ?_) az (fun v hv => ?_)
    · simpa only [inv_div] using inv_pos.mpr (pos σ)
    have c := close ⟨v,hv⟩ (x+y) (-y) hz nz az (dvd_neg.mpr (dv _))
    rwa [add_neg_cancel_right] at c
  simp only [coeff,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_right ax,ite_eq_right az]

theorem ratio_positive {x y : 𝓞 K} {E : ℝ} (he : 0 < E) (nx : x ≠ 0)
    (bound : height x ^ d ≤ E * |fieldNorm x|) (large : E * height y < height x)
    (σ : K →+* ℝ) : 0 < σ (↑(x+y) : K) / σ (x:K) := by
  let φ := Complex.ofRealHom.comp σ
  have big := all_embeddings nx he.le bound φ
  have b : ‖φ y‖ < ‖φ x‖ := (le_height φ y).trans_lt
    (lt_of_mul_lt_mul_left (large.trans_le big) he.le)
  change ‖(σ y : ℂ)‖ < ‖(σ x : ℂ)‖ at b
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at b
  rw [show ((x+y : 𝓞 K) : K) = (x:K) + (y:K) from rfl,map_add]
  rcases le_total 0 (σ x) with h|h
  · rw [abs_of_nonneg h] at b
    exact div_pos (by linarith [(abs_lt.mp b).1]) ((abs_nonneg _).trans_lt b)
  rw [abs_of_nonpos h] at b
  exact div_pos_of_neg_of_neg (by linarith [(abs_lt.mp b).2]) (by linarith [abs_nonneg (σ y)])

end Ray

end
end ACSP.PrimeSeries
