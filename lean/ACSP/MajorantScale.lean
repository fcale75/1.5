import ACSP.PositiveMajorant

/-!
# Scaling representatives of lines

The majorant is quadratic in the vector and independent of
the chosen generator of the negative line.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section

theorem pair_smul (a : ℂ) (x y : V) : pair (a • x) y = a * pair x y := by
  simp only [pair,Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_smul_right (a : ℂ) (x y : V) : pair x (a • y) = conj a * pair x y := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem form_smul (a : ℂ) (x : V) : form (a • x) = Complex.normSq a * form x := by
  rw [form,pair_smul,pair_smul_right,← mul_assoc,Complex.mul_conj]
  simp [form,Complex.mul_re]

theorem majorant_smul (v : Line) (a : ℂ) (x : V) :
    majorant v (a • x) = Complex.normSq a * majorant v x := by
  rw [majorant,form_smul,pair_smul,map_mul,majorant]
  ring

theorem majorant_preserved (v w : Line) {y : V} {a : ℂ}
    (line : a • w.val = y) (e : form y = form v.val)
    {z z' : V} (eq : form z' = form z) (cross : pair z' y = pair z v.val) :
    majorant w z' = majorant v z := by
  subst y
  rw [form_smul] at e
  rw [pair_smul_right] at cross
  have h : height v = Complex.normSq a * height w := by
    unfold height
    rw [← e,mul_neg]
  have n : Complex.normSq a ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact (height_pos v).ne' h
  rw [majorant,majorant,eq,h,← cross,map_mul,Complex.normSq_conj]
  congr 1
  field_simp [(height_pos w).ne']

end
end ACSP.Picard.NegativeLines
