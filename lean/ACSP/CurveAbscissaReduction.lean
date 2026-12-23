import ACSP.CurveHeightRank
import Mathlib.RingTheory.EuclideanDomain

/-! # Reducing the polynomial pair on the line of abscissae -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable [IsAlgClosed k] {f : AddMonoid.End (Points k)} {a b : k[X]}

theorem OnAffine.reduce (h : OnAffine f a b) (nb : b ≠ 0) : RationalX f := by
  intro _
  let d := GCDMonoid.gcd a b
  have nd : d ≠ 0 := gcd_ne_zero_of_right nb
  have l : d * (a/d) = a := EuclideanDomain.mul_div_cancel' nd (gcd_dvd_left _ _)
  have r : d * (b/d) = b := EuclideanDomain.mul_div_cancel' nd (gcd_dvd_right _ _)
  have ne : a ≠ 0 := by simpa using h.fiber_ne nb 0
  refine ⟨a/d,b/d,?_,isCoprime_div_gcd_div_gcd nb,?_,right_div_gcd_ne_zero nb⟩
  · filter_upwards [h,eventually_eval_ne_zero_cofinite nd] with x e nx
    intro y hy
    obtain ⟨t,nt,u,v⟩ := e y hy
    refine ⟨t/d.eval x,div_ne_zero nt nx,?_,?_⟩
    · apply mul_left_cancel₀ nx
      rw [← eval_mul,l,u,← mul_assoc,mul_div_cancel₀ _ nx]
    · apply mul_left_cancel₀ nx
      rw [← eval_mul,r,v,← mul_assoc,mul_div_cancel₀ _ nx]
  · intro z
    apply ne
    rw [← l,z,mul_zero]

theorem rational_of_fraction (nb : b ≠ 0)
    (h : ∀ᶠ x : k in cofinite, ∀ y : k, ∀ e : (E k).toAffine.Nonsingular x y,
      let P := f (Affine.Point.some x y e)
      den P = 1 ∧ a.eval x = num P * b.eval x) : RationalX f := by
  refine OnAffine.reduce (a := a) ?_ nb
  filter_upwards [h,eventually_eval_ne_zero_cofinite nb] with x hx nx
  intro y e
  obtain ⟨d,q⟩ := hx y e
  exact ⟨_,nx,q.trans (mul_comm _ _),by rw [d,mul_one]⟩

end
end ACSP.Inversion.HamiltonCurve.Abscissa
