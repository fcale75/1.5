import ACSP.CurveAbscissaPair

/-! # Recovering the next abscissa from the preceding two -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


def Represents (P : Points k) (a b : k) : Prop :=
  ∃ r : k, r ≠ 0 ∧ a = r * num P ∧ b = r * den P

omit [CharP k 2] in
theorem Represents.nonzero {P : Points k} {a b : k} (h : Represents P a b) :
    a ≠ 0 ∨ b ≠ 0 := by
  obtain ⟨c,hc,rfl,rfl⟩ := h
  exact (Abscissa.nonzero P).imp (mul_ne_zero hc) (mul_ne_zero hc)

def Pair {R : Type} [CommRing R] (x a b c d u v : R) : Prop :=
  c * u = (x*a)^2 + (a+x*b)*b ∧ c*v+d*u = b^2 ∧ d*v = (a+x*b)^2

theorem Represents.step {x y a b c d : k} (h : (E k).toAffine.Nonsingular x y)
    (P : Points k) (hp : Represents P a b)
    (hm : Represents (P - Affine.Point.some x y h) c d) :
    ∃ u v : k, Pair x a b c d u v ∧ Represents (P + Affine.Point.some x y h) u v := by
  let Q := Affine.Point.some x y h
  obtain ⟨r,nr,rfl,rfl⟩ := hp
  obtain ⟨s,ns,rfl,rfl⟩ := hm
  obtain ⟨t,nt,A,B,C⟩ := abscissae P h
  let l := r^2*t/s
  have eq : s*l = r^2*t := by unfold l; field_simp
  refine ⟨l*num (P+Q),l*den (P+Q),?_,l,div_ne_zero (mul_ne_zero (pow_ne_zero _ nr) nt) ns,rfl,rfl⟩
  unfold Pair Q
  refine ⟨?_,?_,?_⟩
  · linear_combination (num (P-Affine.Point.some x y h) * num (P+Affine.Point.some x y h)) * eq - r^2 * A
  · linear_combination (num (P-Affine.Point.some x y h) * den (P+Affine.Point.some x y h) +
      den (P-Affine.Point.some x y h) * num (P+Affine.Point.some x y h)) * eq - r^2 * B
  · linear_combination (den (P-Affine.Point.some x y h) * den (P+Affine.Point.some x y h)) * eq - r^2 * C

omit [CharP k 2] in
theorem Pair.unique {x a b c d u v w z : k} (h : Pair x a b c d u v)
    (g : Pair x a b c d w z) (ne : c ≠ 0 ∨ d ≠ 0) : u = w ∧ v = z := by
  obtain ⟨A,B,C⟩ := h
  obtain ⟨D,E,G⟩ := g
  rcases ne with hc|hd
  · have uw := mul_left_cancel₀ hc (A.trans D.symm)
    subst w
    exact ⟨rfl,mul_left_cancel₀ hc (add_right_cancel (B.trans E.symm))⟩
  · have vz := mul_left_cancel₀ hd (C.trans G.symm)
    subst z
    exact ⟨mul_left_cancel₀ hd (add_left_cancel (B.trans E.symm)),rfl⟩

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
