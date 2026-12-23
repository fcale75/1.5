import ACSP.CurveOddTorsion

/-! # A bound for a rational root of a quadratic over the polynomial ring -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable {a b c d u v : k[X]} {n : ℕ}

omit [CharP k 2] in
theorem root_bound (cop : IsCoprime u v) (nz : u ≠ 0) (mid : c ≠ 0)
    (eq : a * v^2 + b * u^2 = c * (u*v))
    (ha : a.natDegree ≤ n) (hc : c.natDegree ≤ n) : u.natDegree ≤ n := by
  by_cases z : a = 0
  · have dvd : u ∣ c := by
      apply cop.dvd_of_dvd_mul_right
      refine ⟨b,?_⟩
      apply mul_left_cancel₀ nz
      rw [z] at eq
      linear_combination -eq
    exact (natDegree_le_of_dvd dvd mid).trans hc
  have dvd : u ∣ a := by
    apply (cop.pow_right (n := 2)).dvd_of_dvd_mul_right
    exact ⟨c*v-b*u,by linear_combination eq⟩
  exact (natDegree_le_of_dvd dvd z).trans ha

/-- The two possible sums have abscissae given by a quadratic whose
coefficients have bidegree (2,2) in the two input pairs. -/
def quadratic {R : Type} [CommRing R] (a b c d u v : R) : Prop :=
  ((a*c)^2 + (a*d+c*b)*(b*d))*v^2 + (a*d+c*b)^2*u^2 = (b*d)^2*(u*v)

omit [CharP k 2] in
theorem quadratic.degree {m : ℕ} (eq : quadratic a b c d u v)
    (cop : IsCoprime u v) (nu : u ≠ 0) (nv : v ≠ 0) (nb : b ≠ 0) (nd : d ≠ 0)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ m) (hd : d.natDegree ≤ m) :
    u.natDegree ≤ 2*(n+m) ∧ v.natDegree ≤ 2*(n+m) := by
  have t : (a*d+c*b).natDegree ≤ n+m := (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have r : (b*d).natDegree ≤ n+m := natDegree_mul_le.trans (by omega)
  have ne := pow_ne_zero 2 (mul_ne_zero nb nd)
  have mid : ((b*d)^2).natDegree ≤ 2*(n+m) := by rw [natDegree_pow]; omega
  refine ⟨root_bound cop nu ne eq ?_ mid,root_bound (a := (a*d+c*b)^2)
    (b := (a*c)^2 + (a*d+c*b)*(b*d)) cop.symm nv ne ?_ ?_ mid⟩
  · apply (natDegree_add_le _ _).trans
    have s : (a*c).natDegree ≤ n+m := natDegree_mul_le.trans (by omega)
    rw [natDegree_pow]
    exact max_le (by omega) (natDegree_mul_le.trans (by omega))
  · unfold quadratic at eq
    rw [add_comm,mul_comm v u]
    exact eq
  · rw [natDegree_pow]; omega

end
end ACSP.Inversion.HamiltonCurve.Abscissa
