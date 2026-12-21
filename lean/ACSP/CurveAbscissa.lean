import ACSP.CurveOddOrder

/-! # The two abscissae of P − Q and P + Q on y² + y = x³ -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


def num : Points k → k
  | .zero => 1
  | .some x _ _ => x

def den : Points k → k
  | .zero => 0
  | .some _ _ _ => 1

omit [CharP k 2] in
theorem nonzero (P : Points k) : num P ≠ 0 ∨ den P ≠ 0 := by
  cases P <;> simp [num,den]

omit [CharP k 2] in
theorem neg (P : Points k) : num (-P) = num P ∧ den (-P) = den P := by
  cases P with
  | zero => exact ⟨rfl,rfl⟩
  | some x y h => rw [Affine.Point.neg_some]; exact ⟨rfl,rfl⟩

theorem next_to (x y : k) (h : (E k).toAffine.Nonsingular x y) :
    let Q := Affine.Point.some x y h
    num (Q + Q) = x^4 ∧ den (Q + Q) = 1 := by
  obtain ⟨z,hz,e⟩ := twice_x x y h
  rw [two_smul] at e
  dsimp only
  rw [e]
  exact ⟨rfl,rfl⟩

theorem chord {x y z t : k} (h : (E k).toAffine.Nonsingular x y)
    (g : (E k).toAffine.Nonsingular z t) (ne : z ≠ x) :
    let R := Affine.Point.some z t g + Affine.Point.some x y h
    num R = z+x+((t+y)/(z+x))^2 ∧ den R = 1 := by
  dsimp only
  rw [Affine.Point.add_of_X_ne ne]
  change (E k).toAffine.addX z x ((E k).toAffine.slope z x t y) = _ ∧ (1 : k) = _
  rw [Affine.slope_of_X_ne ne]
  simp only [Affine.addX,E,toAffine,sub_eq_add_neg,CharTwo.neg_eq]
  exact ⟨by ring,trivial⟩

theorem chord_pair {x y z t : k} (h : (E k).toAffine.Nonsingular x y)
    (g : (E k).toAffine.Nonsingular z t) (ne : z ≠ x) :
    let P := Affine.Point.some z t g
    let Q := Affine.Point.some x y h
    let d := (z+x)^2
    (x*z)^2 + (z+x) = d * (num (P-Q) * num (P+Q)) ∧
      1 = d * (num (P-Q) + num (P+Q)) := by
  have nz : z+x ≠ 0 := by simpa only [sub_eq_add_neg,CharTwo.neg_eq] using sub_ne_zero.mpr ne
  have hx := (equation x y).mp h.1
  have hz := (equation z t).mp g.1
  dsimp only
  rw [sub_eq_add_neg,Affine.Point.neg_some,(chord _ g ne).1,(chord h g ne).1,Shift.negative]
  constructor
  · field_simp
    grind
  · field_simp
    grind

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
