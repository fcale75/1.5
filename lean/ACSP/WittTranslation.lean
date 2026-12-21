import ACSP.PolarizedBall

/-! # Isometries moving the center of the complex ball -/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I

def translateWitt (u w : ℂ) : V →ₗ[ℂ] V where
  toFun x := ![x 0, x 1 + u * x 0, x 2 - conj u * x 1 + w * x 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

theorem translateWitt_pair {u w : ℂ} (h : w + conj w + u * conj u = 0) (x y : V) :
    pair (translateWitt u w x) (translateWitt u w y) = pair x y := by
  simp [pair,translateWitt]
  linear_combination x 0 * conj (y 0) * h

def dilateWitt (r : ℝ) : V →ₗ[ℂ] V where
  toFun x := ![(r : ℂ)⁻¹ * x 0, x 1, (r : ℂ) * x 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

theorem dilateWitt_pair {r : ℝ} (hr : r ≠ 0) (x y : V) :
    pair (dilateWitt r x) (dilateWitt r y) = pair x y := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp [pair,dilateWitt]
  field_simp

theorem pair_detect {x : V} (h : ∀ y, pair x y = 0) : x = 0 := by
  funext i
  fin_cases i
  · simpa [pair] using h ![0,0,1]
  · simpa [pair] using h ![0,1,0]
  · simpa [pair] using h ![1,0,0]

theorem isometry_bijective (f : V →ₗ[ℂ] V) (h : ∀ x y, pair (f x) (f y) = pair x y) :
    Function.Bijective f := by
  suffices hi : Function.Injective f from ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply pair_detect
  intro y
  rw [← h,hx]
  simp [pair]

end
end ACSP.Picard.NegativeLines

