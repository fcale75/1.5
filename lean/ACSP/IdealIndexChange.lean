import ACSP.WeightSupport

/-! # Changes in the norm of the represented ideal -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

local notation "d" => Module.finrank ℚ K

def indexNorm (A : A₀) (x : 𝓞 K) : ℝ := (idealOf A x).absNorm

theorem index_scaled (A : A₀) {x : 𝓞 K} (hx : x ∈ A.val) :
    (A.val.absNorm : ℝ) * indexNorm A x = |fieldNorm x| := by
  unfold fieldNorm indexNorm
  rw [← Nat.cast_mul,idealOf_norm A hx]
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem index_large (A : A₀) {x : 𝓞 K} (hx : x ∈ A.val) (h : 0 < |fieldNorm x|) :
    1 ≤ indexNorm A x := by
  rw [← index_scaled A hx] at h
  have nonzero : (idealOf A x).absNorm ≠ 0 := by
    intro z
    simp [indexNorm,z] at h
  unfold indexNorm
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr nonzero :
    1 ≤ (idealOf A x).absNorm)

theorem index_change (A : A₀) {x y : 𝓞 K} (hx : x ∈ A.val) (hxy : x+y ∈ A.val) :
    |indexNorm A (x+y) - indexNorm A x| ≤ |fieldNorm (x+y) - fieldNorm x| := by
  have ht : (1:ℝ) ≤ A.val.absNorm := by
    exact_mod_cast (show 1 ≤ A.val.absNorm from Ideal.absNorm_pos_of_nonZeroDivisors A)
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) ht)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ A.val.absNorm by positivity),← abs_mul,
    mul_sub,index_scaled A hx,index_scaled A hxy]
  exact abs_abs_sub_abs_le _ _

theorem val_period (A : A₀) {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    {x y : 𝓞 K} (div : ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y)
    (sign : |fieldNorm (x+y) - fieldNorm x| < |fieldNorm (x+y)|) :
    normChar K χ (idealOf A (x+y)) = normChar K χ (idealOf A x) := by
  apply normChar_period A χ div
  unfold fieldNorm at sign
  exact_mod_cast sign

namespace UnitWeight
variable (W : UnitWeight K) (A : (Ideal (𝓞 K))⁰) {χ : Ideal (𝓞 K) →* ℂ}

theorem lattice_factor (χ : Idl →* ℂ) (s : ℝ) (x : 𝓞 K) :
    W.lattice A χ s x = χ (idealOf A x) * ((W.val x * indexNorm A x ^ (-s) : ℝ) : ℂ) := by
  simp only [lattice,term,idealTerm,mass,indexNorm,Complex.ofReal_mul]
  ring

theorem lattice_change (hz : ∀ I, ‖χ I‖ ≤ 1) {x z : 𝓞 K} (s : ℝ)
    (e : χ (idealOf A z) = χ (idealOf A x)) :
    ‖W.lattice A χ s z - W.lattice A χ s x‖ ≤
      |W.val z * indexNorm A z ^ (-s) - W.val x * indexNorm A x ^ (-s)| := by
  rw [lattice_factor,lattice_factor,e,← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hz _)

theorem lattice_out (χ : Idl →* ℂ) {s : ℝ} (hs : 1 < s) {x : 𝓞 K}
    (hx : x ∉ A.val) : W.lattice A χ s x = 0 := by
  rw [lattice,term,idealOf,dite_eq_right hx]
  simp [idealTerm,mass,Real.zero_rpow (show -s ≠ 0 by linarith)]

end UnitWeight

end
end ACSP.PrimeSeries
