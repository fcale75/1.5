import ACSP.ContinuousTraceKernel

/-! # The trace identity in dimension two

The three-variable identity already implies the quadratic recurrence.
If every characteristic polynomial has a repeated root, half the trace
is a character. No determinant character is assumed. -/
namespace ACSP.TwoLines
open Matrix
noncomputable section

structure PseudoTrace {G k : Type} [Group G] [CommRing k] (t : G → k) : Prop where
  two : t 1 = 2
  cyclic : ∀ x y, t (x*y) = t (y*x)
  triple : ∀ x y z, t (x*y*z) + t (x*z*y) =
    t (x*y)*t z + t (x*z)*t y + t (y*z)*t x - t x*t y*t z

namespace PseudoTrace
variable {G k : Type} [Group G] [Field k] [CharZero k] {t : G → k} (h : PseudoTrace t)

omit [CharZero k] in
theorem of_matrix (ρ : G →* GL (Fin 2) k) : PseudoTrace (fun g => (ρ g).val.trace) where
  two := by simp
  cyclic x y := by simp only [map_mul,Units.val_mul,trace_mul_comm (ρ x).val (ρ y).val]
  triple x y z := by
    simp only [map_mul,Units.val_mul,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring

def determinant (t : G → k) (x : G) : k := (t x ^ 2 - t (x*x)) / 2

include h in
theorem recurrence (x y : G) : t (x*x*y) = t x * t (x*y) - determinant t x * t y := by
  have e := h.triple x x y
  rw [h.cyclic (x*y) x,← mul_assoc] at e
  unfold determinant
  linear_combination e / 2

include h in
theorem repeated_square (all : ∀ x, t x ^ 2 = 4 * determinant t x) (x y : G) :
    t (x*y)^2 = t x^2 * t y^2 / 4 := by
  have double (g : G) : t (g*g) = t g^2 / 2 := by
    have e := all g
    unfold determinant at e
    linear_combination e / 2
  have rhs := h.triple (x*y) x y
  have first : t (x*y*x) = t (x*x*y) := by rw [h.cyclic (x*y) x,mul_assoc]
  have second : t (x*y*y) = t (y*y*x) := by rw [mul_assoc,h.cyclic x]
  have third : t (x*y*y*x) = t (x*x*(y*y)) := by
    rw [h.cyclic (x*y*y) x,mul_assoc,mul_assoc]
  rw [mul_assoc (x*y) x y,double,third,first,second,h.recurrence x y,h.recurrence y x,
    h.recurrence x (y*y),h.cyclic x (y*y),h.recurrence y x,h.cyclic y x,double] at rhs
  linear_combination -2 * rhs - (t y^2 / 4) * all x

include h in
theorem repeated (all : ∀ x, t x ^ 2 = 4 * determinant t x) (x y : G) :
    t (x*y)/2 = t x/2 * (t y/2) := by
  have nz (g : G) : t g ≠ 0 := by
    intro zero
    have h₀ := h.repeated_square all g g⁻¹
    rw [mul_inv_cancel,h.two,zero] at h₀
    norm_num at h₀
  have q := h.repeated_square all (x*x) y
  have d : determinant t x = t x^2 / 4 := by linear_combination -(all x) / 4
  have z : t (x*x) = t x^2 / 2 := by
    unfold determinant at d
    linear_combination -2 * d
  rw [h.recurrence,d,z] at q
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 (nz x)) (nz y))
  linear_combination (t x^2) * h.repeated_square all x y - q

end PseudoTrace
end
end ACSP.TwoLines
