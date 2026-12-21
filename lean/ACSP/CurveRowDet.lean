import ACSP.CurveRowAverage

/-! # Any nonzero intertwiner of the two pairs has nonzero determinant -/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix SplitUnitary
noncomputable section
open scoped Matrix Classical
namespace RowPair
variable {R : Type} [Field R] {A B M N : Two R}


theorem minors {X : Two R} (d : X.det = 0) (i j k l : Fin 2) :
    X i j * X k l = X i l * X k j := by
  rw [det_fin_two,sub_eq_zero] at d
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> first
    | rfl
    | exact mul_comm _ _
    | grind

theorem scalar {X : Two R} (d : X.det = 0) (nz : X ≠ 0) (e : A * X = X * M) :
    ∃ r : R, A * X = r • X := by
  obtain ⟨i,j,h⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  refine ⟨(A*X) i j / X i j,?_⟩
  ext k l
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff h,mul_comm]
  calc
    _ = X i l * (A * X) k j := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_left_comm,minors d i j t l,mul_left_comm]
    _ = (A * X) i j * X k l := by
      rw [e,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_assoc,minors d i l k t,mul_right_comm]

theorem nonsingular [NeZero (2:R)] {X : Two R} (h : Relations A B)
    (e : A*X = X*M) (f : B*X = X*N) (nz : X ≠ 0) : X.det ≠ 0 := by
  intro d
  obtain ⟨a,ea⟩ := scalar d nz e
  obtain ⟨b,eb⟩ := scalar d nz f
  have eq : B * A * X = A * B * X := by
    rw [mul_assoc,ea,Matrix.mul_smul,eb,mul_assoc,eb,Matrix.mul_smul,ea,smul_comm]
  rw [h.anti,neg_mul] at eq
  have zero : A*B*X = 0 := by
    have e₂ : (2:R) • (A*B*X) = 0 := by
      rw [two_smul,← eq_neg_iff_add_eq_zero]
      exact eq.symm
    exact (smul_eq_zero.mp e₂).resolve_left (NeZero.ne _)
  have eq' := congrArg (fun Y => B * (A * Y)) zero
  rw [← mul_assoc A,← mul_assoc A,h.first,neg_mul,one_mul,neg_mul,mul_neg,← mul_assoc,
    h.second,neg_mul,one_mul,neg_neg,mul_zero,mul_zero] at eq'
  exact nz eq'

end RowPair

end
end ACSP.Arithmetic.HamiltonSplit

