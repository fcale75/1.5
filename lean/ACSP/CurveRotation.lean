import ACSP.CurveQuaternion
/-!
# The automorphism of order three

Rotation multiplies x by ω. The three points in its orbit lie
on a horizontal line, counted with multiplicity when x = 0.
Conjugation by the rotation cycles i, j, k.
-/
namespace ACSP.Inversion.HamiltonCurve.Omega
open WeierstrassCurve
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (w : Omega k)

theorem cube : w.val^3 = 1 := by grind [trace]

theorem rotated {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    (E k).toAffine.Nonsingular (w.val*x) y := by
  apply Affine.equation_iff_nonsingular.mp
  rw [equation,mul_pow,w.cube,one_mul]
  exact (equation x y).mp h.1

def rot : Points k → Points k
  | .zero => 0
  | .some x y h => .some (w.val*x) y (w.rotated h)

theorem orbit (P : Points k) : P + w.rot P = -w.rot (w.rot P) := by
  cases P with
  | zero => change (0 : Points k) + 0 = -0; simp
  | some x y h =>
    have ne : y ≠ (E k).toAffine.negY (w.val*x) y := by rw [Shift.negative]; grind
    have m : (E k).toAffine.slope x (w.val*x) y y = 0 := by
      by_cases e : x = w.val*x
      · have z : x = 0 := by grind [trace]
        subst x
        rw [mul_zero, Shift.tangent, zero_pow (by decide : 2 ≠ 0)]
        simpa using ne
      rw [Affine.slope_of_X_ne e,sub_self,zero_div]
    change Affine.Point.some _ _ h + Affine.Point.some _ _ (w.rotated h) =
      -Affine.Point.some _ _ (w.rotated (w.rotated h))
    rw [Affine.Point.add_some (fun e => ne e.2),Affine.Point.neg_some,Affine.Point.some.injEq]
    rw [m]
    simp only [Affine.addY,Affine.negAddY,Shift.negative]
    simp only [Affine.addX,E,toAffine]
    grind [trace]

theorem cycle_i (P : Points k) :
    w.rot (w.left.move P) = w.right.move (w.rot P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Shift.move,rot,Affine.Point.some.injEq,Shift.ordinate,left,right]
    grind [trace]

theorem cycle_j (P : Points k) :
    w.rot (w.right.move P) = w.left.move (w.right.move (w.rot P)) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Shift.move,rot,Affine.Point.some.injEq,Shift.ordinate,left,right]
    grind [trace]

end
end ACSP.Inversion.HamiltonCurve.Omega
