import ACSP.NegativeLines
import Mathlib.Tactic.Positivity

/-!
# A positive definite form attached to a negative line

For a negative line represented by v, reverse the sign of the
Hermitian form on that line. Completing the square in the affine
chart gives positivity without a choice of orthogonal basis.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section

def height (v : Line) : ℝ := -form v.val

theorem height_pos (v : Line) : 0 < height v := neg_pos.mpr v.property.2

def majorant (v : Line) (z : V) : ℝ :=
  form z + 2 * Complex.normSq (pair z v.val) / height v

theorem positive_identity (v : Line) (z : V) :
    height v * majorant v z =
      height v * Complex.normSq (z 1 - z 0 * v.val 1) +
      Complex.normSq ((height v : ℂ) * z 0 + pair z v.val) +
      Complex.normSq (pair z v.val) := by
  have ne := (height_pos v).ne'
  rw [majorant,mul_add,mul_div_cancel₀ _ ne]
  unfold height
  rw [chart _ v.property.1]
  simp only [form,pair,v.property.1,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem positive (v : Line) {z : V} (nz : z ≠ 0) : 0 < majorant v z := by
  have c := height_pos v
  apply pos_of_mul_pos_right _ c.le
  rw [positive_identity]
  have h : 0 ≤ height v * Complex.normSq (z 1 - z 0 * v.val 1) :=
    mul_nonneg c.le (Complex.normSq_nonneg _)
  by_cases b : pair z v.val = 0
  · rw [b,add_zero,map_zero,add_zero,map_mul,Complex.normSq_ofReal]
    by_cases x : z 0 = 0
    · rw [x,zero_mul,sub_zero,map_zero,mul_zero,add_zero]
      have y : z 1 ≠ 0 := by
        intro y
        have last : z 2 = 0 := by simpa [pair,x,y,v.property.1] using b
        apply nz
        funext i
        fin_cases i <;> assumption
      exact mul_pos c (Complex.normSq_pos.mpr y)
    exact add_pos_of_nonneg_of_pos h
      (mul_pos (mul_pos c c) (Complex.normSq_pos.mpr x))
  exact add_pos_of_nonneg_of_pos (add_nonneg h (Complex.normSq_nonneg _))
    (Complex.normSq_pos.mpr b)

theorem continuous_majorant : Continuous (fun p : Line × V => majorant p.1 p.2) := by
  have hp : Continuous (fun p : Line × V => pair p.2 p.1.val) :=
    continuous_pair.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have h : Continuous (fun p : Line × V => height p.1) :=
    (continuous_form.comp (continuous_subtype_val.comp continuous_fst)).neg
  exact (continuous_form.comp continuous_snd).add
    ((continuous_const.mul (Complex.continuous_normSq.comp hp)).div h fun p => (height_pos _).ne')

end
end ACSP.Picard.NegativeLines
