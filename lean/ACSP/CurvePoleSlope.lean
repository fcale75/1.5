import ACSP.CurvePoleCoordinates

/-! # The slope is regular away from the negative of the translating point -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b x y : k}

theorem slope_fraction (h : (E k).toAffine.Nonsingular a b)
    (p : (E k).toAffine.Nonsingular x y)
    (ne : ¬ (x = a ∧ y = (E k).toAffine.negY a b)) :
    ∃ r t : R k, t * dx a = dy b * r ∧ value p r ≠ 0 ∧
      value p t = (E k).toAffine.slope x a y b * value p r := by
  by_cases eq : x = a
  · subst x
    have e := (equation _ _).mp p.1
    have u := (equation _ _).mp h.1
    have hn : y ≠ (E k).toAffine.negY a b := fun z => ne ⟨rfl,z⟩
    rw [Shift.tangent hn]
    rw [Shift.negative] at hn
    have hy : y = b := by grind
    subst y
    refine ⟨dy b + 1,xx k ^ 2 + xx k * scalar k a + scalar k a ^ 2,?_,?_,?_⟩
    · rw [show dy b * (dy b + 1) = dy b ^ 2 + dy b by ring,diff_eq h,dx]
      ring
    · rw [map_add,map_one,dy,map_sub,value_y,value_scalar,sub_self,zero_add]
      exact one_ne_zero
    · simp only [dy,map_add,map_pow,map_mul,map_sub,value_x,value_y,value_scalar,map_one]
      grind
  refine ⟨dx a,dy b,rfl,?_,?_⟩
  · rw [dx,map_sub,value_x,value_scalar]
    exact sub_ne_zero.mpr eq
  · rw [slope_of_X_ne eq,dy,dx,map_sub,map_sub,value_y,value_x,value_scalar,value_scalar,
      div_mul_cancel₀ _ (sub_ne_zero.mpr eq)]

theorem slope_add (h : (E k).toAffine.Nonsingular a b) (p : (E k).toAffine.Nonsingular x y)
    (ne : ¬ (x = a ∧ y = (E k).toAffine.negY a b)) :
    let l := (E k).toAffine.slope x a y b
    (E k).toAffine.addX x a l = l^2 + x + a ∧
    (E k).toAffine.addY x a y l = l * (l^2+x+a+a) + b + 1 := by
  intro l
  have line : l * (x-a) = y-b := by
    by_cases hx : x = a
    · subst x
      have ne' : y ≠ b + 1 := fun e => ne ⟨rfl,e.trans (Shift.negative _ _).symm⟩
      have e := (equation _ _).mp p.1
      have u := (equation _ _).mp h.1
      grind
    rw [show l = _ from slope_of_X_ne (W := (E k).toAffine) (y₁ := y) (y₂ := b) hx,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  simp only [addY,negAddY,Shift.negative,addX,show (E k).toAffine.a₁ = 0 from rfl,
    show (E k).toAffine.a₂ = 0 from rfl]
  grind

end
end ACSP.Inversion.HamiltonCurve.Pole
