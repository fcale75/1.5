import ACSP.CurvePolynomialPair

/-! # The degree recurrence for multiplication on the elliptic curve -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa
variable {a b c d u v : k[X]} {m : ℕ}


omit [CharP k 2] in
theorem product_degree (small : b.natDegree < a.natDegree) :
    ((X*a)^2 + (a+X*b)*b).natDegree = 2*(a.natDegree+1) := by
  have na : a ≠ 0 := fun h => by simp [h] at small
  have low : (a+X*b).natDegree ≤ a.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le le_rfl ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  have top : ((X*a)^2).natDegree = 2 * (a.natDegree + 1) := by
    rw [natDegree_pow,natDegree_mul X_ne_zero na,natDegree_X,add_comm 1]
  refine (natDegree_add_eq_left_of_natDegree_lt ?_).trans top
  rw [top]
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

omit [CharP k 2] in
theorem Pair.degree (pair : Pair X a b c d u v)
    (grows : c.natDegree ≤ a.natDegree) (old : d.natDegree < c.natDegree)
    (small : b.natDegree < a.natDegree) :
    c.natDegree + u.natDegree = 2*(a.natDegree+1) ∧ v.natDegree < u.natDegree := by
  have nc : c ≠ 0 := fun h => by simp [h] at old
  have t := pair.1
  have deg := product_degree small
  rw [← t] at deg
  have nu : u ≠ 0 := fun h => by simp [h] at deg
  rw [natDegree_mul nc nu] at deg
  refine ⟨deg,?_⟩
  have eq : c*v = b^2 - d*u := eq_sub_of_add_eq pair.2.1
  have bound : (c*v).natDegree < c.natDegree + u.natDegree := by
    rw [eq]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · rw [natDegree_pow]; omega
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  by_cases hv : v = 0
  · rw [hv,natDegree_zero]; omega
  rw [natDegree_mul nc hv] at bound
  omega

theorem Pair.derivative (pair : Pair X a b c d u v)
    (nd : d ≠ 0) (dd : derivative d = 0) :
    derivative v = 0 ∧ (derivative c = d → derivative u = v) := by
  have square (r : k[X]) : Polynomial.derivative (r^2) = 0 := by
    rw [derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,map_zero,zero_mul,zero_mul]
  have dv := congrArg Polynomial.derivative pair.2.2
  rw [derivative_mul,dd,zero_mul,zero_add,square] at dv
  have z := (mul_eq_zero.mp dv).resolve_left nd
  refine ⟨z,fun dc => ?_⟩
  have du := congrArg Polynomial.derivative pair.2.1
  rw [map_add,derivative_mul,derivative_mul,dd,dc,z,mul_zero,zero_mul,add_zero,zero_add,square] at du
  have e := eq_neg_of_add_eq_zero_left du
  rw [CharTwo.neg_eq] at e
  exact (mul_left_cancel₀ nd e).symm

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
