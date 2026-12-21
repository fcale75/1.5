import ACSP.UnitaryTranslations
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# An explicit hyperbolic pair from a zero with first coordinate one

Write X = (1,x,y). Its partner is (1,-x,-y)/(2a). The vector
(0,d conjugate(y),-b conjugate(x)) is perpendicular to both.
-/
namespace ACSP.QuasiSplit
open Matrix
open scoped Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3)
local notation "SL" => Matrix.SpecialLinearGroup (Fin 3)
variable {E : Type} [Field E]
variable [StarRing E] [CharZero E]

def pairBasis (a b d x y : E) : Mat E :=
  let h := (2 * a)⁻¹
  !![1, 0, h; x, d * star y, -h*x; y, -b * star x, -h*y]

variable {a b d x y : E}
    (na : a ≠ 0) (iso : a + b*x*star x + d*y*star y = 0)

include na iso in
theorem pair_det : (pairBasis a b d x y).det = 1 := by
  have e : (2 * a) * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero na)
  simp [pairBasis,det_fin_three]
  linear_combination e - 2*(2*a)⁻¹*iso

set_option maxHeartbeats 800000 in
include na iso in
theorem pair_gram (ra : star a = a) (rb : star b = b) (rd : star d = d) :
    (pairBasis a b d x y)ᵀ * diagonal ![a,b,d] *
      (starRingEnd E).mapMatrix (pairBasis a b d x y) = witt (-a*b*d) := by
  have se (u : E) : starRingEnd E u = star u := rfl
  have e : (2 * a) * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero na)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairBasis,witt,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply,
      se,star_inv₀,ra,rb,rd] <;> try ring1
  · linear_combination iso
  · linear_combination e - (2*a)⁻¹ * iso
  · linear_combination b*d * iso
  · linear_combination e - (2*a)⁻¹ * iso
  · linear_combination ((2*a)⁻¹)^2 * iso

include na iso in
theorem pair_change (ra : star a = a) (rb : star b = b) (rd : star d = d) :
    ∃ A : GL (Fin 3) E, A.valᵀ * diagonal ![a,b,d] *
      (starRingEnd E).mapMatrix A.val = witt (-a*b*d) := by
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (pairBasis a b d x y)
    (by rw [pair_det na iso]; exact one_ne_zero),?_⟩
  exact pair_gram na iso ra rb rd

end
end ACSP.QuasiSplit
