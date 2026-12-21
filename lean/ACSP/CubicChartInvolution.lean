import ACSP.CurvePoleSlope

/-! # Interchanging Y and Z on the cubic X³ = YZ(Y+Z)

The involution is P ↦ (0,0) − P. Thus the chart containing infinity
is a translate of the ordinary affine Weierstrass chart. -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

theorem finite_zero (k : Type) [Field k] [CharP k 2] : (E k).toAffine.Nonsingular 0 0 := by
  rw [← Affine.equation_iff_nonsingular,equation]
  simp

def swap (P : Points k) : Points k := .some 0 0 (finite_zero k) - P

theorem swap_zero : swap (0 : Points k) = .some 0 0 (finite_zero k) := sub_zero _

theorem swap_involutive : Function.Involutive (swap (k := k)) := fun P => sub_sub_cancel _ P

theorem swap_finite {x y : k} (h : (E k).toAffine.Nonsingular x y)
    (ne : swap (.some x y h) ≠ 0) :
    ∃ t w, ∃ p : (E k).toAffine.Nonsingular t w, swap (.some x y h) = .some t w p ∧
      y*w = 1 ∧ x*w = t := by
  have e := (equation _ _).mp h.1
  have u := (finite_zero k)
  rw [swap,sub_eq_add_neg,add_comm,Point.neg_some] at ne ⊢
  have nv : ¬(x = 0 ∧ (E k).toAffine.negY x y = (E k).toAffine.negY 0 0) := by
    rintro ⟨a,b⟩
    exact ne (Point.add_of_Y_eq a b)
  have h' : (E k).toAffine.Nonsingular x ((E k).toAffine.negY x y) := by
    rw [← Affine.equation_iff_nonsingular,equation,Shift.negative]
    grind
  rw [Point.add_some nv]
  refine ⟨_,_,_,rfl,?_⟩
  let l := (E k).toAffine.slope x 0 ((E k).toAffine.negY x y) 0
  have hx : l*x = y+1 ∧ l*y = x^2 := by
    by_cases z : x = 0
    · subst x
      have hn : (E k).toAffine.negY 0 y ≠ (E k).toAffine.negY 0 0 := fun a => nv ⟨rfl,a⟩
      simp only [l,Shift.tangent hn,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
      rw [Shift.negative,Shift.negative] at hn
      grind
    have hl : l*x = y+1 := by
      unfold l
      rw [slope_of_X_ne z,Shift.negative,sub_zero,sub_zero,div_mul_cancel₀ _ z]
    exact ⟨hl,mul_right_cancel₀ z (by grind)⟩
  obtain ⟨a,b⟩ := Pole.slope_add u h' nv
  rw [a,b]
  change y * (l * (l^2+x+0+0) + 0 + 1) = 1 ∧ x * (l * (l^2+x+0+0) + 0 + 1) = l^2+x+0
  have t : y * (l^2+x) = x := by grind
  grind

end
end ACSP.Inversion.HamiltonCurve
