import ACSP.PELPlaceScalars

/-! # Restricting the real polarization to one complex summand -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
variable {J : Type} [Fintype J]
local notation "W" => J → V
variable {K : Type} [Field K] (φ : J → K →+* ℂ)
    (c : J → Fin 3 → ℝ) (u : J → ℂ)

variable {u} (pure : ∀ j, (u j).re = 0) (pos : ∀ j, 0 < (u j).im)
include pure in
theorem sum_places (x y : W) :
    realPair c u x y = ∑ j, 2 * (u j).im * (herm (c j) (y j) (x j)).im := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← herm_conj,Complex.conj_im,herm,← Finset.mul_sum,← Complex.re_sum,
    ← Finset.mul_sum,Complex.mul_re,pure]
  ring

variable [DecidableEq J]
include pure in
theorem pair_single_place (j : J) (x y : V) :
    realPair c u (Pi.single j x) (Pi.single j y) =
      2 * (u j).im * (herm (c j) y x).im := by
  rw [sum_places c pure,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,Pi.single_eq_same]
  · intro i _ ne
    simp [ne,herm]
  simp

variable {φ c} {L : (J → V) → (J → V)} (h : PolarizesAll φ c u L) (span : ScalarSpanning φ)

include h span in
theorem PolarizesAll.single (j : J) (x : V) :
    L (Pi.single j x) = Pi.single j (component L j x) := by
  funext i
  rw [← h.component_apply span]
  by_cases e : i = j
  · simp [e]
  let z := (h.component_linear span i).mk' (component L i)
  simp only [Pi.single_eq_of_ne e]
  exact z.map_zero

include h span pure pos in
theorem PolarizesAll.restrict_place (j : J) : Compatible (c j) (component L j) := by
  have cpos : 0 < 2 * (u j).im := mul_pos (by norm_num) (pos j)
  have imag (x y : V) :
      (herm (c j) (component L j x) (component L j y)).im = (herm (c j) x y).im := by
    apply mul_left_cancel₀ cpos.ne'
    rw [← pair_single_place _ pure,← pair_single_place _ pure,
      ← h.single span,← h.single span,h.preserves]
  refine ⟨h.component_linear span j,?_,?_,?_⟩
  · intro x
    change component L j (L (Pi.single j x) j) = _
    rw [h.component_apply span,h.square,Pi.neg_apply,Pi.single_eq_same]
  · intro x y
    refine Complex.ext ?_ (imag x y)
    have e := imag (ι • x) y
    rw [(h.component_linear span j).map_smul,herm_smul,herm_smul,
      Complex.I_mul_im,Complex.I_mul_im] at e
    exact e
  intro x hx
  have ne : (Pi.single j x : W) ≠ 0 := fun e => hx (by simpa using congrFun e j)
  have hp := h.positive _ ne
  rw [h.single span,pair_single_place _ pure] at hp
  exact pos_of_mul_pos_right hp cpos.le

end
end ACSP.Picard.Sim.PEL
