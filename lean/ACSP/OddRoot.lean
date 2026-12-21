import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.Defs

/-! # Injectivity of reduction on roots of order prime to the characteristic -/
namespace ACSP.Balls
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

theorem odd_root (σ : R →+* k) {d : ℕ} (nd : (d:k) ≠ 0) {x : R}
    (hx : x^d = 1) (red : σ x = 1) : x = 1 := by
  have nz : (∑ i ∈ Finset.range d, x^i) ≠ 0 := by
    intro h
    exact nd (by simpa [map_sum,red] using congrArg σ h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((geom_sum_mul x d).trans
    (sub_eq_zero.mpr hx))).resolve_left nz)

end ACSP.Balls
