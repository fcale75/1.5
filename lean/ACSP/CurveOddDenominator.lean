import ACSP.CurvePoleLifts
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # The denominator of the abscissa of an odd multiple -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

open Abscissa

theorem derivative_odd {f : k[X]} (odd : Odd f.natDegree) :
    (derivative f).natDegree + 1 = f.natDegree := by
  obtain ⟨t,ht⟩ := odd
  have nz : f ≠ 0 := by intro z; rw [z,natDegree_zero] at ht; omega
  have cast : ((↑(2*t) : k) + 1) = 1 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add]
  have nz' : (derivative f).coeff (2*t) ≠ 0 := by
    rw [coeff_derivative,cast,mul_one,← ht]
    exact leadingCoeff_ne_zero.mpr nz
  have := le_natDegree_of_ne_zero nz'
  have lt := natDegree_derivative_lt (p := f) (by omega)
  omega

theorem square_denominator [IsAlgClosed k] (A : Multiple k n) (odd : Odd n) :
    ∃ s : k[X], A.bottom = s^2 ∧ 2*s.natDegree + 1 = n^2 ∧ s ≠ 0 := by
  have onto : Function.Surjective (frobenius k 2) := fun y =>
    IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
  obtain ⟨s,eq⟩ := Polynomial.map_surjective _ onto (Polynomial.contract 2 A.bottom)
  have e : A.bottom = s^2 := by
    rw [← map_frobenius_expand 2 s,map_expand,eq,expand_contract 2 A.derivative_den (by decide)]
  have d := derivative_odd (f := A.top) (by rw [A.degree]; exact odd.pow)
  rw [A.separable odd,e,natDegree_pow,A.degree] at d
  refine ⟨s,e,d,?_⟩
  intro z
  apply A.formula.nonzero_den (Nat.zero_lt_of_lt A.proper)
  rw [e,z,zero_pow (by decide)]

end
end ACSP.Inversion.HamiltonCurve.Pole
