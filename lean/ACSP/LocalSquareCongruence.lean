import ACSP.CompletedIdealOrder

/-! # Squares and square roots of one modulo four times a uniformizer -/
namespace ACSP.QuadraticForms
noncomputable section
open IsDiscreteValuationRing IsLocalRing Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hp : Irreducible π)

include hp in
theorem divides_two {z : R} (h : ¬ 2 * π ∣ z) : z ∣ 2 := by
  rcases le_total (addVal R z) (addVal R 2) with le|le
  · exact addVal_le_iff_dvd.mp le
  obtain ⟨u,rfl'⟩ := addVal_le_iff_dvd.mp le
  rw [rfl']
  suffices hu : IsUnit u by simpa only [mul_one] using mul_dvd_mul (dvd_refl (2:R)) (hu.dvd (a:=1))
  by_contra bad
  have m : u ∈ maximalIdeal R := (mem_maximalIdeal u).mpr bad
  rw [hp.maximalIdeal_eq,Ideal.mem_span_singleton] at m
  apply h
  rw [rfl']
  exact mul_dvd_mul (dvd_refl _) m

include hp in
theorem root_congruence [CharZero R] {y : R} (h : 2 * π * 2 ∣ y^2 - 1) :
    2 * π ∣ y - 1 ∨ 2 * π ∣ y + 1 := by
  by_contra! bad
  have d := mul_dvd_mul (divides_two hp bad.1) (divides_two hp bad.2)
  rw [show (y-1)*(y+1) = y^2 - 1 by ring] at d
  have m := h.trans d
  rw [show 2 * π * 2 = (2*2)*π by ring] at m
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  apply (mul_dvd_mul_iff_left (mul_ne_zero two_ne_zero two_ne_zero)).mp
  rwa [mul_one]

include hp in
theorem square_congruence [HenselianRing R (maximalIdeal R)] {y : R}
    (h : 2 * π * 2 ∣ y - 1) : ∃ x : R, x^2 = y := by
  obtain ⟨a,ha⟩ := h
  let f : R[X] := X^2 + (X + C (-(π*a)))
  have monic : f.Monic := monic_X_pow_add (by rw [degree_X_add_C]; norm_num)
  have root : f.eval 0 ∈ maximalIdeal R := by
    rw [hp.maximalIdeal_eq,Ideal.mem_span_singleton]
    simp [f]
  have der : IsUnit ((Ideal.Quotient.mk (maximalIdeal R)) (f.derivative.eval 0)) := by
    simp [f,derivative_pow]
  obtain ⟨x,hx,_⟩ := HenselianRing.is_henselian f monic 0 root der
  simp only [IsRoot,f,eval_add,eval_pow,eval_X,eval_C] at hx
  refine ⟨1+2*x,?_⟩
  linear_combination 4*hx - ha

end
end ACSP.QuadraticForms
