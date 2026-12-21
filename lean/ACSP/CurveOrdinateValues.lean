import ACSP.CurveOrdinateEquation

/-! # Distinguishing a multiple from its negative -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

open Abscissa
variable {x y z t a b c d u v : k}

theorem chord_offset (h : (E k).toAffine.Nonsingular x y)
    (g : (E k).toAffine.Nonsingular z t) (ne : z ≠ x)
    (e : d*v = (b*z+x*b)^2) (next : Represents
      (Point.some z t g + Point.some x y h) u v) :
    offset x (b*z) b d u = b^2 * (t+y) := by
  obtain ⟨l,_,eq,ev⟩ := next
  rw [(chord h g ne).1] at eq
  rw [(chord h g ne).2,mul_one] at ev
  rw [ev] at e
  have nz : z+x ≠ 0 := by simpa only [sub_eq_add_neg,CharTwo.neg_eq] using sub_ne_zero.mpr ne
  have hx := (equation _ _).mp h.1
  have hz := (equation _ _).mp g.1
  rw [offset,eq,← mul_assoc,e,show b*z+x*b = b*(z+x) by ring,mul_pow,mul_assoc,mul_add,
    ← mul_pow,mul_div_cancel₀ _ nz]
  grind

theorem offset_value (h : (E k).toAffine.Nonsingular x y)
    (g : (E k).toAffine.Nonsingular z t) (e : Pair x a b c d u v)
    (mid : Represents (Point.some z t g) a b)
    (prior : Represents (Point.some z t g - Point.some x y h) c d)
    (next : Represents (Point.some z t g + Point.some x y h) u v) :
    offset x a b d u = b^2 * (t+y) := by
  have ha : a = b*z := by
    obtain ⟨r,_,rfl,rfl⟩ := mid
    simp [num,den]
  subst a
  by_cases ne : z = x
  · subst z
    rcases one_fiber h g with eq|eq
    · rw [eq,sub_self] at prior
      obtain ⟨r,_,_,hd⟩ := prior
      have hd' : d = 0 := hd.trans (mul_zero _)
      rw [Point.some.injEq] at eq
      unfold offset
      grind
    · rw [eq,neg_add_cancel] at next
      obtain ⟨r,_,_,hv⟩ := next
      have hv' : v = 0 := hv.trans (mul_zero _)
      rw [Point.neg_some,Point.some.injEq,Shift.negative] at eq
      have := e.2.1
      unfold offset
      grind
  exact chord_offset h g ne e.2.2 next

end
end ACSP.Inversion.HamiltonCurve.Pole
