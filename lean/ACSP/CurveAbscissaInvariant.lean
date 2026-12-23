import ACSP.CurveAbscissaReduction
import ACSP.CurvePoleSpecialization

/-! # A fraction invariant under negation descends to the x-line

Write numerator and denominator as A + y B and C + y D.
Taking both values over the same x gives A = z C and B = z D.
This works in characteristic two without dividing by two. -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

theorem nonvanishing {r : Pole.R k} (ne : r ≠ 0) :
    ∀ᶠ x : k in cofinite, ∀ y : k, ∀ h : (E k).toAffine.Nonsingular x y,
      Pole.value h r ≠ 0 := by
  obtain ⟨a,b,rfl⟩ := Pole.represent r
  have n := Pole.norm_ne ne
  rw [Pole.expr_norm] at n
  filter_upwards [eventually_eval_ne_zero_cofinite n] with x hx
  intro y h z
  rw [Pole.value_expr] at z
  apply hx
  rw [Pole.normPoly,eval_add,eval_add,eval_mul,eval_pow,eval_pow,eval_pow,eval_mul,eval_X]
  have e := (equation x y).mp h.1
  grind

omit [CharP k 2] in
theorem both_coefficients {a b c d y z : k}
    (h : a+y*b = z*(c+y*d)) (j : a+(y+1)*b = z*(c+(y+1)*d)) :
    a = z*c ∧ b = z*d := by
  constructor
  · linear_combination (y+1)*h - y*j
  · linear_combination j - h

variable [IsAlgClosed k] {f : AddMonoid.End (Points k)}

theorem invariant_fraction (r s : Pole.R k) (ns : s ≠ 0)
    (h : ∀ᶠ x : k in cofinite, ∀ y : k, ∀ e : (E k).toAffine.Nonsingular x y,
      let P := f (Affine.Point.some x y e)
      den P = 1 ∧ Pole.value e r = num P * Pole.value e s) : RationalX f := by
  obtain ⟨a,b,rfl⟩ := Pole.represent r
  obtain ⟨c,d,rfl⟩ := Pole.represent s
  have sep : ∀ᶠ x : k in cofinite, ∀ y : k, ∀ e : (E k).toAffine.Nonsingular x y,
      let P := f (Affine.Point.some x y e)
      den P = 1 ∧ a.eval x = num P * c.eval x ∧ b.eval x = num P * d.eval x := by
    filter_upwards [h] with x hx
    intro y e
    have eq := (hx y e).2
    have negated := (hx _ ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr e)).2
    rw [Pole.value_expr,Pole.value_expr] at eq
    rw [← Affine.Point.neg_some e,map_neg,(neg _).1,Pole.value_expr,Pole.value_expr,
      Shift.negative] at negated
    exact ⟨(hx y e).1,both_coefficients eq negated⟩
  by_cases zero : c = 0
  · have nd : d ≠ 0 := by
      intro e
      apply ns
      simp [Pole.expr,e,zero]
    apply rational_of_fraction (a := b) nd
    filter_upwards [sep] with x hx
    exact fun y e => ⟨(hx y e).1,(hx y e).2.2⟩
  apply rational_of_fraction (a := a) zero
  filter_upwards [sep] with x hx
  exact fun y e => ⟨(hx y e).1,(hx y e).2.1⟩

end
end ACSP.Inversion.HamiltonCurve.Abscissa
