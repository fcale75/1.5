import ACSP.CurvePoleVariables

/-! # Cancellation and the remaining common multiplier -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b x y : k} {j : R k}

omit [CharP k 2] in
theorem generator_nonzero (hj : idealAt a b ^ n = Ideal.span {j})
    (p : (E k).toAffine.Nonsingular x y) (ne : ¬(x = a ∧ y = b)) : value p j ≠ 0 := by
  intro zero
  have eq (v : R k) (hv : v ∈ idealAt a b) : value p v = 0 := by
    have mem := Ideal.pow_mem_pow hv n
    rw [hj,Ideal.mem_span_singleton] at mem
    obtain ⟨w,hw⟩ := mem
    have e := congrArg (value p) hw
    rw [map_pow,map_mul,zero,zero_mul] at e
    exact eq_zero_of_pow_eq_zero e
  obtain ⟨u,v⟩ := denominators a b
  have e := eq _ u
  have f := eq _ v
  rw [dx,map_sub,value_x,value_scalar,sub_eq_zero] at e
  rw [dy,map_sub,value_y,value_scalar,sub_eq_zero] at f
  exact ne ⟨e,f⟩

theorem multiplier (h : (E k).toAffine.Nonsingular a b)
    (hj : idealAt a b ^ n = Ideal.span {j}) :
    ∃ H : R k, dx a ^ n = j * H ∧ ∀ {x y} (p : (E k).toAffine.Nonsingular x y),
      ¬(x = a ∧ y = (E k).toAffine.negY a b) → value p H ≠ 0 := by
  obtain ⟨u,e⟩ := factor h hj
  refine ⟨bar k j * u.val,by rw [← e,mul_comm (bar k j),mul_assoc],?_⟩
  intro x y p ne
  have hb := congrArg (Ideal.map (bar k)) hj
  rw [Ideal.map_pow,ideal_bar,Ideal.map_span,Set.image_singleton] at hb
  rw [map_mul]
  exact mul_ne_zero (generator_nonzero hb p ne) (u.isUnit.map (value p)).ne_zero

omit [CharP k 2] in
theorem cancellation {v H w r N : R k} {a : k} (nj : j ≠ 0)
    (e : dx a ^ n = j * H) (div : v = j * w) (cross : r^n * v = dx a ^ n * N) :
    r^n * w = H * N := by
  apply mul_left_cancel₀ nj
  rw [mul_left_comm,← div,← mul_assoc j,← e,cross]

end
end ACSP.Inversion.HamiltonCurve.Pole
