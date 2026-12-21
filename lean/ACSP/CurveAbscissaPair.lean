import ACSP.CurveAbscissa

/-! # Homogeneous addition formulas, including the point at infinity -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


theorem abscissae (P : Points k) {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    let Q := Affine.Point.some x y h
    ∃ c : k, c ≠ 0 ∧
      (x*num P)^2 + (num P+x*den P)*den P = c * (num (P-Q)*num (P+Q)) ∧
      den P^2 = c * (num (P-Q)*den (P+Q) + den (P-Q)*num (P+Q)) ∧
      (num P+x*den P)^2 = c * (den (P-Q)*den (P+Q)) := by
  have c : num (0 : Points k) = 1 := rfl
  have d : den (0 : Points k) = 0 := rfl
  have u := (next_to x y h).1
  have v := (next_to x y h).2
  dsimp only
  cases P with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [show (Affine.Point.zero : Points k) = 0 from rfl,zero_sub,zero_add,(neg _).1,(neg _).2,c,d]
    simp only [num,den]
    grind
  | some z t g =>
    by_cases eq : z = x
    · subst z
      rcases one_fiber h g with e | e
      · rw [e,sub_self,u,v,c,d]
        refine ⟨1,one_ne_zero,?_⟩
        simp only [num,den]
        grind
      · rw [e,neg_add_cancel,sub_eq_add_neg,← neg_add,(neg _).1,(neg _).2,
          (neg _).1,(neg _).2,u,v,c,d]
        refine ⟨1,one_ne_zero,?_⟩
        simp only [num,den]
        grind
    have nz : z+x ≠ 0 := by simpa only [sub_eq_add_neg,CharTwo.neg_eq] using sub_ne_zero.mpr eq
    have m := chord_pair h g eq
    have de : den (Affine.Point.some z t g - Affine.Point.some x y h) = 1 := by
      rw [sub_eq_add_neg,Affine.Point.neg_some]
      exact (chord _ g eq).2
    refine ⟨(z+x)^2,pow_ne_zero _ nz,?_⟩
    rw [de,(chord h g eq).2]
    simpa only [num,den,one_pow,mul_one,one_mul,and_true] using m

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
