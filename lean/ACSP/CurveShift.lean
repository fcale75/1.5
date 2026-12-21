import ACSP.HamiltonCurve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-!
# The automorphisms of the curve giving the Hamilton generators

The substitution (x,y) ↦ (x+a,y+a²x+b) preserves y²+y=x³ for
a³=1 and b²+b=1. A nonvertical line of slope m goes to one of
slope m+a², including the tangent case. Thus it preserves addition.
-/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

structure Shift (k : Type) [Field k] where
  a : k
  b : k
  cube : a^3 = 1
  trace : b^2+b = 1

namespace Shift
variable (u : Shift k)

def ordinate (x y : k) := y + u.a^2*x + u.b

theorem on_curve {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    (E k).toAffine.Nonsingular (x+u.a) (u.ordinate x y) := by
  apply Affine.equation_iff_nonsingular.mp
  have hz := (equation x y).mp h.1
  rw [equation]
  unfold ordinate
  grind [cube,trace]

def move : Points k → Points k
  | .zero => 0
  | .some x y h => .some (x + u.a) (u.ordinate x y) (u.on_curve h)

theorem negative (x y : k) : (E k).toAffine.negY x y = y+1 := by
  simp [Affine.negY,E,toAffine,CharTwo.neg_eq,sub_eq_add_neg]

theorem vertical (x y z t : k) :
    (x+u.a = z+u.a ∧ u.ordinate x y = (E k).toAffine.negY (z+u.a) (u.ordinate z t)) ↔
      x = z ∧ y = (E k).toAffine.negY z t := by
  rw [negative,negative,add_left_inj]
  unfold ordinate
  grind

theorem tangent {x y t : k} (ne : y ≠ (E k).toAffine.negY x t) : (E k).toAffine.slope x x y t = x^2 := by
  rw [Affine.slope_of_Y_ne rfl ne,negative]
  have den : y - (y+1) = 1 := by grind
  have three : (3:k) = 1 := by grind
  simp [E,toAffine,den,three]

theorem slope {x y z t : k} (h : ¬(x = z ∧ y = (E k).toAffine.negY z t)) :
    (E k).toAffine.slope (x+u.a) (z+u.a) (u.ordinate x y) (u.ordinate z t) =
      (E k).toAffine.slope x z y t + u.a^2 := by
  by_cases eq : x = z
  · subst z
    have ne := mt (u.vertical x y x t).mp h
    rw [tangent (fun he => ne ⟨rfl,he⟩),tangent (fun he => h ⟨rfl,he⟩)]
    grind
  rw [Affine.slope_of_X_ne (mt add_right_cancel eq),Affine.slope_of_X_ne eq,
    add_sub_add_right_eq_sub]
  have hn := sub_ne_zero.mpr eq
  unfold ordinate
  field_simp
  ring

theorem sum_x (x z m : k) :
    (E k).toAffine.addX x z m + u.a = (E k).toAffine.addX (x+u.a) (z+u.a) (m+u.a^2) := by
  simp only [Affine.addX,E,toAffine]
  grind [cube]

theorem sum_y (x y z m : k) :
    u.ordinate ((E k).toAffine.addX x z m) ((E k).toAffine.addY x z y m) =
      (E k).toAffine.addY (x+u.a) (z+u.a) (u.ordinate x y) (m+u.a^2) := by
  unfold Affine.addY Affine.negAddY
  rw [negative,negative,← u.sum_x]
  unfold ordinate
  ring

theorem add (P Q : Points k) : u.move (P + Q) = u.move P + u.move Q := by
  cases P with
  | zero => change u.move (0 + Q) = 0 + u.move Q; simp
  | some x y hx =>
    cases Q with
    | zero => rfl
    | some z t hz =>
      change u.move (.some _ _ hx + .some _ _ hz) = .some _ _ (u.on_curve hx) + .some _ _ (u.on_curve hz)
      by_cases h : x = z ∧ y = (E k).toAffine.negY z t
      · obtain ⟨e,f⟩ := (u.vertical x y z t).mpr h
        rw [Affine.Point.add_of_Y_eq h.1 h.2,Affine.Point.add_of_Y_eq e f]
        rfl
      rw [Affine.Point.add_some h,Affine.Point.add_some (mt (u.vertical x y z t).mp h)]
      simp only [move,Affine.Point.some.injEq,u.slope h]
      exact ⟨u.sum_x _ _ _,u.sum_y _ _ _ _⟩

def endomorphism : AddMonoid.End (Points k) where
  toFun := u.move
  map_zero' := rfl
  map_add' := u.add

end Shift
end
end ACSP.Inversion.HamiltonCurve
